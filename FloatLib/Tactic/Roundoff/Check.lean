/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLib.Util.Digits
public meta import Lean.Elab.Command
public meta import Lean.Meta.Eval
public meta import FloatLib.Numerics.Enclosure.Expression.ElementaryTable
public import FloatLib.Floats.Formats.Flocq.Theory.Special.FTZ
public import FloatLib.Tactic.Roundoff.Backward -- shake: keep (public reexport)
public import FloatLib.Tactic.Roundoff.Check.Inputs

/-!
# Is a generated bound useful at an input?

A bound `|computed - reference| ≤ relative * |reference| + absolute` holds for every input that
meets its premises, and still says nothing where it is not zero and as large as the reference: there
the theorem does not even fix the sign of the result. That happens where the computation cancels, as
`1 / (1 + s) - 1` does for a small `s`, or a sum of terms `p * (log p - log q)` for `p` close to
`q`.

`#roundoff_check` evaluates a generated statement at inputs: those the command is given, and
sampled ones for the arguments it is not given. It runs the program on them, evaluates the
reference and the budgets of the statement, and reports the error, the bound and their ratio. It
warns where the bound is not zero and at least the magnitude of the reference, and where the
enclosures do not settle whether it is below that magnitude. A zero bound fixes the result itself.
Where the statement concludes several bounds, a conjunction, each is a part with its own report.

Real values are enclosed by rational intervals, with the library's interval arithmetic
(`FloatLib.Numerics.Interval`). A value stays exact through field operations as long as it is
short, and a decoded binary value is short however small it is. A long endpoint is rounded
outward to a number of significant bits, so the precision of an enclosure is relative to its
magnitude. Square roots, exponentials and logarithms are enclosed, and the integer roundings of a
real value, such as the mantissa of a rounding to a grid, are read off its enclosure. Where the
enclosures do not settle the report at the first precision, the statement is evaluated again at
higher ones (`precisions`): where they leave the warning, the printed digits or a premise open,
and where they are too wide for the evaluation to go on, as for an integer rounding they do not
determine or a divisor they do not separate from zero. A report that the last precision does not
settle says so, and an evaluation that fails at every precision reports its error. The half-ulp
budgets of an absolute bound are read through the spacing of the format's grid, and a branch on
real values by their enclosures, with both branches enclosed where these do not settle it. A
decoded value that is not finite is zero, as `toReal` reads it. It is a report: the values come
from interval arithmetic and from running the program, the command proves nothing, and no
generated theorem depends on it.
-/

public meta section

namespace FloatLib.Floats.Formats.BinaryInterchange.Roundoff

open Lean Meta Elab Command Qq
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

namespace Check

/-! ## Rational enclosures

A `Range` is an interval with rational endpoints, under the names the report uses. Its
arithmetic is the library's interval arithmetic: each operation below is the operation of
`Interval.Exact`, of `Interval.Total` or of the binary-grid enclosures of the exponential and the
logarithm on the same endpoints. Each operation takes the precision `bits` of the evaluation, and
the rounding of a long endpoint to `bits` significant bits is `Interval.dyadicDown` or
`Interval.dyadicUp`. -/

/-- The precision of the first evaluation: the significant bits that a long endpoint keeps once
it is rounded, and the fractional bits of the grid of the enclosures of the exponential and the
logarithm. -/
def gridBits : Nat := 320

/-- The precisions at which `#roundoff_check` evaluates a statement, in order, until its report
is settled (`Outcome.settled`). -/
def precisions : List Nat := [gridBits, 4 * gridBits, 16 * gridBits]

/-- `base ^ exponent` as a rational, for an exponent of either sign. -/
def power (base : Nat) (exponent : Int) : ℚ :=
  if exponent ≥ 0 then (base : ℚ) ^ exponent.toNat else 1 / (base : ℚ) ^ (-exponent).toNat

/-- Flocq's magnitude of a positive rational `q` in a base of at least two: the exponent `e` with
`base ^ (e - 1) ≤ q < base ^ e`. -/
def magnitude (base : Nat) (q : ℚ) : Int := Id.run do
  -- The digit counts of the numerator and the denominator give the exponent or the one below.
  let mut exponent : Int := (Nat.log base q.num.toNat : Int) - (Nat.log base q.den : Int)
  for _ in [0:2] do
    if power base exponent ≤ q then exponent := exponent + 1
  for _ in [0:2] do
    if q < power base (exponent - 1) then exponent := exponent - 1
  return exponent

/-- The bits that the rational `q` occupies: those of its numerator and those of its denominator
without its factors of two. A dyadic number, such as a decoded binary value, occupies the bits
of its numerator however small it is. -/
def length (q : ℚ) : Nat :=
  -- The lowest set bit of the denominator, its largest power of two.
  let lowest := q.den - (q.den &&& (q.den - 1))
  q.num.natAbs.log2 + (q.den / lowest).log2

/-- `q` rounded down to `bits` significant bits: the largest multiple of `2 ^ (e - bits)` that is
at most `q`, for the exponent `e` with `2 ^ (e - 1) ≤ |q| < 2 ^ e` (`Interval.dyadicDown`). Zero
stays zero. -/
def floorTo (q : ℚ) (bits : Nat := gridBits) : ℚ :=
  if q == 0 then 0 else Interval.dyadicDown ((bits : Int) - magnitude 2 |q|) q

/-- `q` rounded up to `bits` significant bits: the least multiple of `2 ^ (e - bits)` that is at
least `q`, for the exponent `e` with `2 ^ (e - 1) ≤ |q| < 2 ^ e` (`Interval.dyadicUp`). Zero
stays zero. -/
def ceilTo (q : ℚ) (bits : Nat := gridBits) : ℚ :=
  if q == 0 then 0 else Interval.dyadicUp ((bits : Int) - magnitude 2 |q|) q

/-- A rational enclosure `[lower, upper]` of a real number. -/
structure Range where
  /-- A lower bound. -/
  lower : ℚ
  /-- An upper bound. -/
  upper : ℚ
  deriving Inhabited

namespace Range

/-- The enclosure as an interval of the library's interval arithmetic. -/
def toInterval (range : Range) : Interval ℚ := ⟨range.lower, range.upper⟩

/-- The interval `I` as an enclosure. -/
def ofInterval (I : Interval ℚ) : Range := ⟨I.lo, I.hi⟩

/-- The enclosure of a rational number by itself. -/
def point (q : ℚ) : Range := ⟨q, q⟩

/-- Whether the enclosure is one point, so that the value is known exactly. -/
def isPoint (range : Range) : Bool := range.lower == range.upper

/-- Whether the enclosure gives its value to the digits a report prints: one point, or an
enclosure of one sign whose width is at most `2 ^ -32` of its magnitude. -/
def tight (range : Range) : Bool :=
  range.isPoint || ((0 < range.lower || range.upper < 0) &&
    (range.upper - range.lower) * 2 ^ 32 ≤ min |range.lower| |range.upper|)

/-- The enclosure with each long endpoint, one whose `length` is above `2 * bits`, rounded
outward to `bits` significant bits, so that a long evaluation keeps short endpoints and the
precision of the enclosure is relative to its magnitude. A short value stays exact. -/
def trim (range : Range) (bits : Nat := gridBits) : Range :=
  ⟨if length range.lower ≤ 2 * bits then range.lower else floorTo range.lower bits,
    if length range.upper ≤ 2 * bits then range.upper else ceilTo range.upper bits⟩

/-- The sum of two enclosures (`Interval.Exact.add`). -/
def add (a b : Range) (bits : Nat := gridBits) : Range :=
  trim (ofInterval (Interval.Exact.add a.toInterval b.toInterval)) bits

/-- The negation of an enclosure (`Interval.Exact.neg`). -/
def neg (a : Range) : Range := ofInterval (Interval.Exact.neg a.toInterval)

/-- The difference of two enclosures. -/
def sub (a b : Range) (bits : Nat := gridBits) : Range := a.add b.neg bits

/-- The product of two enclosures (`Interval.Exact.mul`). -/
def mul (a b : Range) (bits : Nat := gridBits) : Range :=
  trim (ofInterval (Interval.Exact.mul a.toInterval b.toInterval)) bits

/-- The reciprocal of an enclosure: zero for the point zero, as `0⁻¹ = 0` in Lean's fields, and
`Interval.inv?` for an enclosure that excludes zero. `none` for any other enclosure. -/
def inv? (a : Range) (bits : Nat := gridBits) : Option Range :=
  if a.isPoint && a.lower == 0 then some (point 0) else
    (Interval.inv? Interval.Internal.rationalOutwardRounding a.toInterval).map fun I =>
      trim (ofInterval I) bits

/-- The magnitude of an enclosure (`Interval.Exact.abs`). -/
def abs (a : Range) : Range := ofInterval (Interval.Exact.abs a.toInterval)

/-- The larger of two enclosures. -/
def max (a b : Range) : Range := ⟨Max.max a.lower b.lower, Max.max a.upper b.upper⟩

/-- The enclosure of a value that lies in one of two enclosures (`Interval.Exact.hull`). -/
def hull (a b : Range) : Range := ofInterval (Interval.Exact.hull a.toInterval b.toInterval)

/-- The smaller of two enclosures. -/
def min (a b : Range) : Range := ⟨Min.min a.lower b.lower, Min.min a.upper b.upper⟩

/-- A natural power of an enclosure (`Interval.Exact.powNat`). -/
def pow (a : Range) (n : Nat) (bits : Nat := gridBits) : Range :=
  trim (ofInterval (Interval.Exact.powNat a.toInterval n)) bits

/-- An enclosure of the square root, which is zero below zero as `Real.sqrt` is
(`Interval.Total.sqrt`), with its long endpoints rounded outward (`trim`). Before that rounding,
the enclosure of the root of an endpoint `q` is at most `1 / (q.den * 2 ^ bits)` wide
(`Interval.Total.sqrtPoint_width_le`), which is at most `2 ^ -bits` of the root, and the rounding
moves a long endpoint outward by less than `2 ^ (1 - bits)` of its magnitude. -/
def sqrt (a : Range) (bits : Nat := gridBits) : Range :=
  trim (ofInterval (Interval.Total.sqrt a.toInterval bits)) bits

/-- An enclosure of `exp q` on the grid of `bits` fractional bits, with Taylor degree 60
(`Enclosure.BinaryGrid.exp`). Below zero it is the reciprocal of the enclosure of `exp (-q)`, so
that its precision is relative to its value however negative `q` is. -/
def expPoint (q : ℚ) (bits : Nat := gridBits) : Range :=
  if 0 ≤ q then ofInterval (Enclosure.BinaryGrid.exp q 60 bits)
  else
    let positive := ofInterval (Enclosure.BinaryGrid.exp (-q) 60 bits)
    match positive.inv? bits with
    | some reciprocal => reciprocal
    | none => ofInterval (Enclosure.BinaryGrid.exp q 60 bits)

/-- An enclosure of the exponential of an enclosure. -/
def exp (a : Range) (bits : Nat := gridBits) : Range :=
  ofInterval (Interval.monotoneBounds (fun q => (expPoint q bits).toInterval) a.toInterval)

/-- An enclosure of `2 * artanh z` for `|z| < 1`: the logarithm of `(1 + z) / (1 - z)` on the
grid of `bits` fractional bits, with series degree `bits / 2` (`Interval.gridLogBounds?`). -/
def twoArtanh (z : ℚ) (bits : Nat := gridBits) : Range :=
  match Interval.gridLogBounds? (.point ((1 + z) / (1 - z))) (bits / 2) bits with
  | some I => ofInterval I
  | none => point 0

/-- The grid enclosure of `log q` for `0 < q`, with series degree `bits / 2`. Outside that domain
the report keeps the totalized `twoArtanh` convention, which evaluates the logarithm at `1` when
`q = -1`. -/
def logPoint (q : ℚ) (bits : Nat := gridBits) : Range :=
  if 0 < q then ofInterval (Enclosure.BinaryGrid.log q (bits / 2) bits)
  else twoArtanh ((q - 1) / (q + 1)) bits

/-- An enclosure of the logarithm of an enclosure above zero. -/
def log? (a : Range) (bits : Nat := gridBits) : Option Range :=
  if 0 < a.lower then
    some (ofInterval
      (Interval.monotoneBounds (fun q => (logPoint q bits).toInterval) a.toInterval))
  else none

end Range

/-- `q` in scientific notation with `digits` significant digits (`Util.significantDigits`),
rounded to nearest, or down (toward `-∞`) for `up := some false` and up (toward `+∞`) for
`up := some true`. -/
def format (q : ℚ) (digits : Nat := 4) (up : Option Bool := none) : String := Id.run do
  if q == 0 then return "0"
  let (mantissa, exponent) := Util.significantDigits q digits up
  let text := toString mantissa
  let body := if digits ≤ 1 then text else s!"{text.take 1}.{text.drop 1}"
  let sign := if q < 0 then "-" else ""
  return if exponent == 0 then s!"{sign}{body}" else s!"{sign}{body}e{exponent}"

/-- The enclosure `range` as a report prints it: its value with `digits` significant digits where
it is tight (`Range.tight`), and otherwise its two ends rounded outward, the lower end down and
the upper end up, so that the printed interval contains the enclosure. A tight value is rounded to
nearest, and for an upper bound (`upper`) its upper end is rounded up, so that the printed number
is at least the value too. -/
def Range.text (range : Range) (digits : Nat) (upper : Bool := false) : String :=
  if range.tight then
    if upper then format range.upper digits (up := some true) else format range.lower digits
  else s!"in [{format range.lower digits (up := some false)}, \
    {format range.upper digits (up := some true)}]"

/-! ## Evaluating a statement -/

/-- What the evaluation of one statement has computed: the rational values of the decoded
floating-point terms it ran, the decisions it ran, and the enclosures of the real values it has
named (`named`), at the precision `bits`. -/
structure Memo where
  /-- The precision of the evaluation: the significant bits of a rounded endpoint and the
  fractional bits of the grid of the elementary enclosures. -/
  bits : Nat := gridBits
  /-- The rational value of each term that was run, `none` when it is not finite. -/
  values : Std.HashMap Lean.Expr (Option ℚ) := {}
  /-- The truth of each closed proposition whose decision was run. -/
  decisions : Std.HashMap Lean.Expr Bool := {}
  /-- The enclosures of the named real values, by number. -/
  ranges : Array Range := #[]
  /-- The scalars sampled for the statement (`scalars`), in their order. -/
  sampled : Array Lean.Expr := #[]
  /-- The programs that the command has compiled (`program`), by the function each one runs. A
  command that samples one input compiles none. -/
  programs? : Option (IO.Ref (Std.HashMap Lean.Expr Name)) := none
  /-- The conjuncts of the conclusion that state no bound on the result, which have no report. -/
  unread : Nat := 0
  /-- Whether an enclosure at this precision was too wide to settle something that a higher
  precision may settle: a comparison of real values, an integer that a real value determines, a
  divisor or the argument of a logarithm apart from zero. -/
  coarse : Bool := false

/-- The evaluation of one statement. -/
abbrev EvalM := StateRefT Memo MetaM

/-- Throw `message` for a value that the enclosures at this precision are too wide to give, and
record that a higher precision may give it (`Memo.coarse`). -/
def throwCoarse {α : Type} (message : MessageData) : EvalM α := do
  modify ({ · with coarse := true })
  throwError message

/-- The key under which a real term carries the number of its known enclosure. -/
def rangeKey : Name := `roundoffCheckRange

/-- A real term that stands for a value with the enclosure `range`: the state of a loop is
evaluated once and then read through such terms, however often the next step reads it. -/
def named (range : Range) : EvalM Lean.Expr := do
  let index := (← get).ranges.size
  modify fun memo => { memo with ranges := memo.ranges.push range }
  return .mdata (KVMap.empty.insert rangeKey (.ofNat index)) q((0 : ℝ))

/-- The enclosure that `term` stands for, when `named` made it. -/
def named? (term : Lean.Expr) : EvalM (Option Range) := do
  let .mdata data _ := term | return none
  let some (.ofNat index) := data.find rangeKey | return none
  return (← get).ranges[index]?

/-- `term` as a function of the sampled scalars that occur in it, with those scalars: the terms
that two inputs give are then one function at two lists of scalars. A negated literal is replaced
before the literal inside it. `none` when no sampled scalar occurs. -/
def function? (term : Lean.Expr) (sampled : Array Lean.Expr) :
    MetaM (Option (Lean.Expr × Array Lean.Expr)) := do
  let used := sampled.filter fun scalar => (term.find? (· == scalar)).isSome
  if used.isEmpty then return none
  let binders ← used.mapM fun _ => return mkFVar (← mkFreshFVarId)
  let mut body := term
  for negated in [true, false] do
    let mut places : Std.HashMap Lean.Expr Lean.Expr := {}
    for scalar in used, binder in binders do
      if scalar.isAppOf ``Neg.neg == negated then places := places.insert scalar binder
    body := body.replace places.get?
  let mut function := body.abstract binders
  for index in (List.range used.size).reverse do
    function := .lam ((`scalar).appendIndexAfter index) (← inferType used[index]!) function .default
  if function.hasFVar || function.hasMVar || function.hasLevelParam then return none
  return some (function, used)

/-- The closed term that `run` evaluates for `term`. When the command samples several inputs and
`term` reads sampled scalars, it is the program compiled for the function of those scalars that
`term` is (`function?`), at these scalars: the command compiles that function at its first input
and runs it at the others. The program is an ordinary definition, which the kernel checks. A
function that is not well typed, as one whose proofs read a scalar, or that the kernel does not
accept as a definition is not compiled, and `term` is evaluated as it is. -/
def program (term : Lean.Expr) : EvalM Lean.Expr := do
  let memo ← get
  let some programs := memo.programs? | return term
  let some (function, used) ← function? term memo.sampled | return term
  if let some name := (← programs.get).get? function then return mkAppN (mkConst name) used
  try
    unless ← Meta.isTypeCorrect function do return term
    let name := mkPrivateName (← getEnv) (← mkFreshUserName `_roundoffCheck)
    let declaration := Declaration.defnDecl {
      name, levelParams := [], type := ← inferType function, value := function
      hints := ReducibilityHints.opaque, safety := .safe }
    modifyEnv (markMeta · name)
    withOptions (fun options => ((options.setBool `Elab.async false).setBool
        `compiler.postponeCompile false).setBool `compiler.relaxedMetaCheck true) do
      addAndCompile declaration
    programs.modify (·.insert function name)
    return mkAppN (mkConst name) used
  catch _ => return term

/-- Run the closed term `term`, of type `Option (Int × Nat)`, in the interpreter. Compiling the
program at its inputs is not counted against the heartbeats of the command. The compiled code of
an imported definition must be there to run: a file of the module system has it for the modules
it imports with `meta import`, and the error says so. -/
def run (term : Lean.Expr) : MetaM (Option (Int × Nat)) := do
  if term.hasFVar || term.hasMVar then
    throwError "roundoff_check: `{term}` is not determined by the inputs"
  try
    withTheReader Core.Context ({ · with maxHeartbeats := 0 }) do
      unsafe evalExpr (Option (Int × Nat)) q(Option (Int × Nat)) term (safety := .unsafe)
  catch error =>
    let reason ← error.toMessageData.toString
    let hint := if (reason.splitOn "Could not find native implementation").length > 1 then
        "\nThe compiled code of that definition is not available here. In a file that starts \
          with `module`, import its module with `meta import` as well."
      else ""
    throwError "roundoff_check: could not evaluate `{term}`: {reason}{hint}"

/-- `run` on the program of `term` (`program`), and on `term` itself when the command compiles no
program for it or the program does not evaluate. -/
def runProgram (term : Lean.Expr) : EvalM (Option (Int × Nat)) := do
  if term.hasFVar || term.hasMVar then return ← run term
  let shared ← withTheReader Core.Context ({ · with maxHeartbeats := 0 }) (program term)
  if shared == term then run term else
    try run shared catch _ => run term

/-- The closed natural number `term` as a literal, when a bounded reduction finds one. Such a
number, like the half units in the last place of a rounding attribute, needs no compiled code. -/
def literal? (term : Lean.Expr) : MetaM (Option Nat) := do
  if term.hasFVar || term.hasMVar then return none
  tryCatchRuntimeEx
    (withTheReader Core.Context ({ · with maxHeartbeats := 2000 * 1000 }) <|
      withCurrHeartbeats do
        let reduced ← whnfD term
        return reduced.rawNatLit? <|> reduced.nat?)
    fun _ => return none

/-- The rational value of the closed term `value`, computed by running `decode value`, a term of
type `Option ℚ`: `none` for a value that is not finite. Each term is run once. -/
def rational (value decode : Lean.Expr) : EvalM (Option ℚ) := do
  if let some known := (← get).values.get? value then return known
  let pair ← mkAppM ``Option.map #[q(fun q : ℚ => (q.num, q.den)), decode]
  let result := (← runProgram pair).map fun (numerator, denominator) => mkRat numerator denominator
  modify fun memo => { memo with values := memo.values.insert value result }
  return result

/-- The truth of the closed proposition `condition`, decided by `decidable`, by running it. Each
proposition is run once. -/
def decide (condition decidable : Lean.Expr) : EvalM Bool := do
  if let some known := (← get).decisions.get? condition then return known
  let test := mkApp5 (mkConst ``ite [Level.one]) q(Option (Int × Nat)) condition decidable
    q(some ((1 : Int), (1 : Nat))) q((none : Option (Int × Nat)))
  let result := (← run test).isSome
  modify fun memo => { memo with decisions := memo.decisions.insert condition result }
  return result

/-- The entries of the closed list `list`, in order. -/
partial def entries (list : Lean.Expr) (found : Array Lean.Expr := #[]) :
    MetaM (Array Lean.Expr) := do
  let list ← whnf list
  if list.isAppOfArity ``List.cons 3 then
    return ← entries (list.getArg! 2) (found.push (list.getArg! 1))
  if list.isAppOfArity ``List.nil 1 then return found
  throwError "roundoff_check: `{list}` is not a list of known entries"

/-- An exponent function of one of Flocq's families, with its parameters as integer terms. -/
inductive Grid where
  /-- `Flocq.fixExp emin`: every exponent is `emin`. -/
  | fix (emin : Lean.Expr)
  /-- `Flocq.fltExp emin prec`, gradual underflow: the exponent `max (e - prec) emin` at the
  magnitude `e`. -/
  | flt (emin prec : Lean.Expr)
  /-- `Flocq.ftzExp emin prec`, abrupt underflow: the exponent `e - prec` at a magnitude `e` from
  `emin + prec` on, and `emin + prec - 1` below it. -/
  | ftz (emin prec : Lean.Expr)
  /-- `Flocq.flxExp prec`, fixed precision: the exponent `e - prec` at every magnitude `e`. -/
  | flx (prec : Lean.Expr)

/-- The family of the exponent function `fexp`. A definition that stands for one, as
`Model.fexpOf` does, is unfolded. Any other function gives `none`. -/
partial def grid? (fexp : Lean.Expr) (fuel : Nat := 8) : MetaM (Option Grid) := do
  let fexp := fexp.consumeMData.eta
  if fexp.isAppOfArity ``FloatLib.Floats.Formats.Flocq.fixExp 1 then
    return some (.fix fexp.appArg!)
  if fexp.isAppOfArity ``FloatLib.Floats.Formats.Flocq.fltExp 2 then
    return some (.flt (fexp.getArg! 0) (fexp.getArg! 1))
  if fexp.isAppOfArity ``FloatLib.Floats.Formats.Flocq.ftzExp 2 then
    return some (.ftz (fexp.getArg! 0) (fexp.getArg! 1))
  if fexp.isAppOfArity ``FloatLib.Floats.Formats.Flocq.flxExp 1 then
    return some (.flx fexp.appArg!)
  if fuel == 0 then return none
  let some unfolded ← unfoldDefinition? fexp | return none
  grid? unfolded.headBeta (fuel - 1)

/-- The exponent of the spacing at zero of the grid of the exponent function `fexp`, read off its
family (`grid?`): `some (some e)` when `Flocq.ulp β fexp 0 = β ^ e`, and `some none` when
`Flocq.ulp β fexp 0 = 0`.

* `Flocq.fixExp emin` and `Flocq.fltExp emin prec` give their least exponent `emin`
  (`Flocq.ulp_zero_fix`, `Flocq.ulp_zero_flt`).
* `Flocq.ftzExp emin prec` gives `Flocq.ftzThreshold emin prec`, written out as
  `emin + prec - 1` (`Flocq.ulp_zero_ftz`).
* `Flocq.flxExp prec` has no least exponent and gives `some none` (`Flocq.ulp_zero_flx`).

Any other function gives `none`: no finite number of its values shows whether it has a least
exponent. -/
def ulpZeroExponent? (fexp : Lean.Expr) : MetaM (Option (Option Lean.Expr)) := do
  match ← grid? fexp with
  | some (.fix emin) | some (.flt emin _) => return some (some emin)
  | some (.ftz emin prec) =>
      return some (some (← mkAppM ``HSub.hSub #[← mkAppM ``HAdd.hAdd #[emin, prec],
        toExpr (1 : Int)]))
  | some (.flx _) => return some none
  | none => return none

/-- The truth of `premise` at the inputs when it is a relation `a R b` of real values by `<`, `≤`,
`>`, `≥`, `=` or `≠`: `some (some true)` when `x R y` holds for every `x` in the enclosure that
`real` gives `a` and every `y` in that of `b`, `some (some false)` when it holds for none of them,
and `some none` otherwise or when `real` fails. `none` when `premise` is no such relation.
Enclosures that overlap are recorded as too wide (`Memo.coarse`). -/
private def decideComparison? (real : Lean.Expr → EvalM Range) (premise : Lean.Expr) :
    EvalM (Option (Option Bool)) := do
  let overlap : EvalM (Option (Option Bool)) := do
    modify ({ · with coarse := true })
    return some none
  -- `(strict, swapped)` for an order.
  let order? : Option (Bool × Bool) :=
    if premise.isAppOfArity ``LT.lt 4 then some (true, false)
    else if premise.isAppOfArity ``LE.le 4 then some (false, false)
    else if premise.isAppOfArity ``GT.gt 4 then some (true, true)
    else if premise.isAppOfArity ``GE.ge 4 then some (false, true)
    else none
  if let some (strict, swapped) := order? then
    if (← whnfR (premise.getArg! 0)).isConstOf ``Real then
      try
        let first ← real (premise.getArg! 2)
        let second ← real (premise.getArg! 3)
        let (left, right) := if swapped then (second, first) else (first, second)
        if left.upper < right.lower || (!strict && left.upper ≤ right.lower) then
          return some (some true)
        if left.lower > right.upper || (strict && left.lower ≥ right.upper) then
          return some (some false)
        return ← overlap
      catch _ => return some none
  let negated := premise.isAppOfArity ``Ne 3
  if negated || premise.isAppOfArity ``Eq 3 then
    if (← whnfR (premise.getArg! 0)).isConstOf ``Real then
      try
        let left ← real (premise.getArg! 1)
        let right ← real (premise.getArg! 2)
        if left.isPoint && right.isPoint && left.lower == right.lower then
          return some (some !negated)
        if left.upper < right.lower || right.upper < left.lower then return some (some negated)
        return ← overlap
      catch _ => return some none
  return none

/-- The one-point enclosure of the closed real term `value` at the rational that running `decode`,
a term of type `Option ℚ`, gives (`rational`), and zero when it gives `none`, for a value that is
not finite: `toReal` reads a NaN or an infinity as zero. -/
private def decoded (value decode : Lean.Expr) : EvalM Range := do
  return .point ((← rational value decode).getD 0)

/-- The value of the closed natural number `term`, computed by running
`some (Int.ofNat term, 1)` (`run`), which throws when it cannot evaluate the term. -/
private def natural? (term : Lean.Expr) : MetaM (Option Nat) := do
  let some (n, _) ← run (← mkAppM ``some
    #[← mkAppM ``Prod.mk #[← mkAppM ``Int.ofNat #[term], q((1 : Nat))]]) | return none
  return some n.toNat

/-- `base ^ exponent` for an exponent of at most `2 ^ 24` in magnitude, and an error beyond, where
the power is too long to write out. -/
private def gridPower (base : Nat) (exponent : Int) : EvalM ℚ := do
  unless exponent.natAbs ≤ 2 ^ 24 do
    throwError "roundoff_check: the spacing `{base} ^ {exponent}` of a grid is too long to write \
      out"
  return power base exponent

/-- `base ^ e` for the exponent `e = fexp (magnitude base q)` of the grid of the exponent function
`fexp` at `q ≠ 0`, and at `q = 0` for the least exponent `e` that the family of `fexp` states
(`ulpZeroExponent?`), with the exponents evaluated by `integer`; at `q = 0` the spacing is `0`
for a family that states no least exponent.
For `q ≥ 0` and the base `base` of `β`, this is the spacing `Flocq.ulp β fexp q`. An error at zero
when `ulpZeroExponent?` does not read the family of `fexp`, and, as for every spacing
(`gridPower`), when the exponent is beyond `2 ^ 24` in magnitude. -/
private def spacing (integer : Lean.Expr → EvalM Int) (base : Nat) (fexp : Lean.Expr) (q : ℚ) :
    EvalM ℚ := do
  if q == 0 then
    -- The spacing at zero is that of the least exponent, which the family states.
    match ← ulpZeroExponent? fexp with
    | some (some exponent) => return ← gridPower base (← integer exponent)
    | some none => return 0
    | none =>
        throwError "roundoff_check: no spacing at zero for the grid of \
          `{fexp}`: its exponent function is none of `Flocq.fixExp`, \
          `Flocq.flxExp`, `Flocq.fltExp` and `Flocq.ftzExp`"
  gridPower base (← integer (mkApp fexp (toExpr (magnitude base q))))

/-- An enclosure of the spacings `Flocq.ulp β fexp x` at every `x` whose magnitude `|x|` lies in
`range`, an enclosure of nonnegative values, in the base `base` of `β`, with the exponents
evaluated by `integer`. The spacing is constant on each magnitude but not monotone in general: it
drops at the threshold of abrupt underflow. For a family that `grid?` reads, the enclosure is the
least and the largest spacing over the magnitudes that `range` meets, and where `range` meets
zero over every smaller magnitude and the spacing at zero. For another exponent function it is
the least and the largest spacing over the magnitudes that a positive `range` meets, at most 65
of them, and an error otherwise. -/
private def spacings (integer : Lean.Expr → EvalM Int) (base : Nat) (fexp : Lean.Expr)
    (range : Range) : EvalM Range := do
  if range.isPoint then return .point (← spacing integer base fexp range.lower)
  let top := magnitude base range.upper
  let bottom? := if 0 < range.lower then some (magnitude base range.lower) else none
  match ← grid? fexp with
  | some grid =>
      -- The least exponent, `none` for the spacing zero at zero, and the largest one.
      let (least?, largest) ← match grid with
        | .fix emin => do
            let emin ← integer emin
            pure (some emin, emin)
        | .flt emin prec => do
            let (emin, prec) := (← integer emin, ← integer prec)
            let exponentAt (e : Int) : Int := Max.max (e - prec) emin
            pure (some ((bottom?.map exponentAt).getD emin), exponentAt top)
        | .flx prec => do
            let prec ← integer prec
            pure (bottom?.map (· - prec), top - prec)
        | .ftz emin prec => do
            let (emin, prec) := (← integer emin, ← integer prec)
            -- Below the magnitude `emin + prec`, and at zero, the exponent is `emin + prec - 1`.
            let small := emin + prec - 1
            let onlyLarge := bottom?.any (· ≥ emin + prec)
            if top < emin + prec then pure (some small, small)
            else if onlyLarge then pure (bottom?.map (· - prec), top - prec)
            else pure (some emin, Max.max small (top - prec))
      let lower ← match least? with
        | some exponent => gridPower base exponent
        | none => pure 0
      return ⟨lower, ← gridPower base largest⟩
  | none =>
      let some bottom := bottom? |
        throwCoarse m!"roundoff_check: no spacing for an enclosure of zero on the grid of \
          `{fexp}`: its exponent function is none of `Flocq.fixExp`, `Flocq.flxExp`, \
          `Flocq.fltExp` and `Flocq.ftzExp`"
      unless top - bottom ≤ 64 do
        throwCoarse m!"roundoff_check: the enclosure of the argument of a spacing of the grid of \
          `{fexp}` meets more than 65 magnitudes"
      let mut result? : Option Range := none
      for offset in List.range (top - bottom).toNat.succ do
        let value ← gridPower base (← integer (mkApp fexp (toExpr (bottom + offset))))
        result? := some (match result? with
          | some range => ⟨Min.min range.lower value, Max.max range.upper value⟩
          | none => .point value)
      return result?.getD (.point 0)

/-- Whether `term` mentions the real numbers, which no compiled program computes. -/
def mentionsReal (term : Lean.Expr) : Bool := (term.find? (·.isConstOf ``Real)).isSome

/-- The value of the closed integer `term`, computed by running `some (term, 1)` (`run`). -/
private def runInteger (term : Lean.Expr) : MetaM Int := do
  let some (value, _) ← run (← mkAppM ``some #[← mkAppM ``Prod.mk #[term, q((1 : Nat))]]) |
    throwError "roundoff_check: no value for `{term}` at these inputs"
  return value

/-- The indices of a sum over the finset `set` of the type `domain`, in order: for `Finset.univ`
of `Fin n`, each `⟨i, h⟩` with `i < n` and a placeholder `h` (`assumed`), and for
`Finset.range n`, each natural number below `n`, where `n` is run (`natural?`). `none` for any
other sum. -/
private def indices? (domain set : Lean.Expr) : MetaM (Option (List Lean.Expr)) := do
  let domain ← whnfR domain
  if set.isAppOf ``Finset.univ && domain.isAppOfArity ``Fin 1 then
    let some n ← natural? domain.appArg! | return none
    let indices ← (List.range n).mapM fun index => do
      let bound := assumed (← mkAppM ``LT.lt #[mkNatLit index, domain.appArg!])
      mkAppM ``Fin.mk #[mkNatLit index, bound]
    return some indices
  if set.isAppOfArity ``Finset.range 1 then
    let some n ← natural? set.appArg! | return none
    return some ((List.range n).map mkNatLit)
  return none

/-- The condition of the branch `term`, an `ite` or a `dite`, its decision and its two
alternatives, those of a `dite` at a placeholder proof (`assumed`). `none` for another term. -/
private def alternatives? (term : Lean.Expr) :
    Option (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) :=
  let arguments := term.getAppArgs
  if term.isAppOfArity ``ite 5 then
    some (arguments[1]!, arguments[2]!, arguments[3]!, arguments[4]!)
  else if term.isAppOfArity ``dite 5 then
    some (arguments[1]!, arguments[2]!, mkApp arguments[3]! (assumed arguments[1]!),
      mkApp arguments[4]! (assumed (mkNot arguments[1]!)))
  else none

/-- `term` with each integer subterm that a real value determines, such as the floor `⌊x⌋` of a
real `x`, replaced by its value by `integer`, so that a decision about it can run. -/
private partial def concrete (integer : Lean.Expr → EvalM Int) (term : Lean.Expr) :
    EvalM Lean.Expr := do
  unless mentionsReal term do return term
  if !term.hasLooseBVars && (← whnfR (← inferType term)).isConstOf ``Int then
    return toExpr (← integer term)
  match term with
  | .app function argument =>
      return .app (← concrete integer function) (← concrete integer argument)
  | .mdata data inner => return .mdata data (← concrete integer inner)
  | _ => return term

mutual

/-- `term`, a pair, as an explicit pair: a component of a pair, the state of a loop after its
steps, or a definition of these. -/
partial def pair (term : Lean.Expr) : EvalM Lean.Expr := do
  let term ← whnfCore (← instantiateMVars term)
  if term.isAppOfArity ``Prod.mk 4 then return term
  if term.isAppOfArity ``Prod.fst 3 then return ← pair ((← pair term.appArg!).getArg! 2)
  if term.isAppOfArity ``Prod.snd 3 then return ← pair ((← pair term.appArg!).getArg! 3)
  if let .proj ``Prod index inner := term then
    return ← pair ((← pair inner).getArg! (index + 2))
  if term.isAppOfArity ``List.foldl 5 then return ← pair (← fold term)
  let some next ← unfoldDefinition? term |
    throwError "roundoff_check: no value for `{term}` at these inputs"
  pair next

/-- `term` with each real part of it evaluated and named (`named`): a real term, or a pair of
such terms. A part of another type, such as the accumulator of the program, stays as it is. -/
partial def freeze (term : Lean.Expr) : EvalM Lean.Expr := do
  let type ← whnfR (← inferType term)
  if type.isConstOf ``Real then return ← named (← real term)
  if type.isAppOfArity ``Prod 2 then
    let explicit ← pair term
    return mkAppN explicit.getAppFn #[type.getArg! 0, type.getArg! 1,
      ← freeze (explicit.getArg! 2), ← freeze (explicit.getArg! 3)]
  return term

/-- The state of the loop `List.foldl step initial list` after its steps, with the real parts
of each state evaluated before the next step reads them. -/
partial def fold (term : Lean.Expr) : EvalM Lean.Expr := do
  let step := term.getArg! 2
  let mut state ← freeze (term.getArg! 3)
  for entry in ← entries (term.getArg! 4) do
    state ← freeze (mkApp2 step state entry).headBeta
  return state

/-- Which branch the condition `condition` of an `if` selects, with its decision `decidable`:
a condition on real values by their enclosures (`premise`), `none` when they do not settle it,
and any other condition by running its decision. -/
partial def branch (condition decidable : Lean.Expr) : EvalM (Option Bool) := do
  if mentionsReal condition then premise condition
  else some <$> decide condition decidable

/-- The integer value of the closed term `term`. A term that mentions no real value is run. An
exponent of Flocq's grid, which is defined through a real logarithm, is computed from the
enclosure of its real argument. The floor and the ceiling of a real value are read off its
enclosure where both ends give the same integer, and so are the definitions built from them, such
as Flocq's integer roundings `nearestEven`, `truncRound` and `roundingFunction mode`, through
their branches and integer arithmetic. An enclosure that does not determine the integer is an
error that a higher precision may lift (`throwCoarse`). -/
partial def integer (term : Lean.Expr) : EvalM Int := do
  let term := (← instantiateMVars term).consumeMData.headBeta
  unless mentionsReal term do return ← runInteger term
  if let .letE _ _ value body _ := term then return ← integer (body.instantiate1 value)
  let arguments := term.getAppArgs
  let undetermined {α : Type} (what : Lean.Expr) : EvalM α :=
    throwCoarse m!"roundoff_check: the enclosure of `{what}` does not determine the integer \
      `{term}`"
  if let some (condition, decidable, first, second) := alternatives? term then
    match ← branch condition decidable with
    | some true => return ← integer first
    | some false => return ← integer second
    | none =>
        let (first, second) := (← integer first, ← integer second)
        unless first == second do undetermined condition
        return first
  match term.getAppFn.constName?, arguments.size with
  | some ``FloatLib.Floats.Formats.Flocq.magnitude, 2 =>
      let range := (← real arguments[1]!).abs
      if range.isPoint && range.lower == 0 then return 0
      let base ← integer (← mkAppM ``Int.ofNat #[← mkAppM ``Radix.base #[arguments[0]!]])
      let lower := magnitude base.toNat range.lower
      unless 0 < range.lower && lower == magnitude base.toNat range.upper do
        throwCoarse m!"roundoff_check: the enclosure of `{arguments[1]!}` does not determine \
          its exponent"
      return lower
  | some ``FloatLib.Floats.Formats.Flocq.cexp, 4 =>
      let exponent ← integer
        (mkApp2 (mkConst ``FloatLib.Floats.Formats.Flocq.magnitude) arguments[0]! arguments[3]!)
      integer (mkApp arguments[1]! (toExpr exponent))
  | some ``Int.floor, 5 | some ``Int.ceil, 5 =>
      let range ← real arguments[4]!
      let round (q : ℚ) : Int := if term.isAppOf ``Int.floor then q.floor else q.ceil
      unless round range.lower == round range.upper do undetermined arguments[4]!
      return round range.lower
  | some ``HAdd.hAdd, 6 | some ``HSub.hSub, 6 | some ``HMul.hMul, 6 =>
      unless (← whnfR arguments[2]!).isConstOf ``Int do
        throwError "roundoff_check: no value for `{term}` at these inputs"
      let (left, right) := (← integer arguments[4]!, ← integer arguments[5]!)
      return if term.isAppOf ``HAdd.hAdd then left + right
        else if term.isAppOf ``HSub.hSub then left - right else left * right
  | some ``Neg.neg, 3 => return -(← integer arguments[2]!)
  | _, _ =>
      -- An integer that a real value determines is read through its definition.
      let next ← whnfCore term
      if next != term then return ← integer next
      let some unfolded ← unfoldDefinition? term |
        throwError "roundoff_check: no value for `{term}` at these inputs"
      integer unfolded

/-- Whether the proposition `premise` holds at the inputs: `some` when the evaluation settles it.
A comparison or an equality of real values is settled by their enclosures, when these are
separated or are one point. A conjunction, a disjunction, a negation and an implication are
settled through their parts, and a decidable proposition about data by running its decision,
also one about the integers that real values determine (`concrete`). A condition on every step
of a loop is not settled. A premise that an enclosure too wide at this precision leaves open is
recorded (`Memo.coarse`), so that a higher precision tries it again. -/
partial def premise (premise : Lean.Expr) : EvalM (Option Bool) := do
  let premise ← whnfCore (← instantiateMVars premise)
  if premise.isConstOf ``True then return some true
  if premise.isConstOf ``False then return some false
  if let some (left, right) := premise.and? then
    return match ← Check.premise left, ← Check.premise right with
      | some false, _ | _, some false => some false
      | some true, some true => some true
      | _, _ => none
  if premise.isAppOfArity ``Or 2 then
    return match ← Check.premise (premise.getArg! 0), ← Check.premise (premise.getArg! 1) with
      | some true, _ | _, some true => some true
      | some false, some false => some false
      | _, _ => none
  if premise.isAppOfArity ``Not 1 then return (← Check.premise premise.appArg!).map (!·)
  if let .forallE _ domain body _ := premise then
    -- An implication between two propositions: its conclusion counts where its premise holds.
    if body.hasLooseBVars || !(← isProp domain) then return none
    match ← Check.premise domain with
    | some false => return some true
    | some true => return ← Check.premise body
    | none => return none
  if let some verdict ← decideComparison? real premise then return verdict
  -- A proposition with no binder about integers that real values determine, as `Even ⌊x⌋`.
  let binders := (premise.find? fun term => term.isLambda || term.isForall).isSome
  let premise ← if mentionsReal premise && !binders then
      try concrete integer premise catch _ => pure premise
    else pure premise
  if mentionsReal premise then return none
  let some decidable ← synthInstance? (← mkAppM ``Decidable #[premise]) | return none
  try return some (← decide premise decidable) catch _ => return none

/-- An enclosure of the closed real term `term`, at the precision of the evaluation: field
operations by rational interval arithmetic whose long ends are rounded outward to that many
significant bits, square roots, exponentials and logarithms by enclosures, a decoded
floating-point value by running the program that computes it, the spacing of a floating-point
grid from the exponents of its argument, the cast of an integer that a real value determines from
its enclosure (`integer`), a branch by its condition, a loop step by step, and any other term
through its definition. Division and inversion by an exact zero give zero, as they do in Lean's
fields, and so does a negative power of zero. A divisor, an inverted value or the base of a negative
power whose enclosure meets zero, and the argument of a logarithm whose enclosure meets zero and
reaches above it, are errors that a higher precision may lift (`throwCoarse`). -/
partial def real (term : Lean.Expr) : EvalM Range := do
  let term ← instantiateMVars term
  if let some known ← named? term then return known
  let term := term.consumeMData.headBeta
  if let .letE _ _ value body _ := term then return ← real (body.instantiate1 value)
  let bits := (← get).bits
  let arguments := term.getAppArgs
  let fail {α : Type} : EvalM α :=
    throwError "roundoff_check: no value for `{term}` at these inputs"
  if let some (condition, decidable, first, second) := alternatives? term then
    return ← match ← branch condition decidable with
      | some true => real first
      | some false => real second
      | none => return (← real first).hull (← real second)
  match term.getAppFn.constName?, arguments.size with
  | some ``HAdd.hAdd, 6 => return (← real arguments[4]!).add (← real arguments[5]!) bits
  | some ``HSub.hSub, 6 => return (← real arguments[4]!).sub (← real arguments[5]!) bits
  | some ``HMul.hMul, 6 => return (← real arguments[4]!).mul (← real arguments[5]!) bits
  | some ``HDiv.hDiv, 6 =>
      let some inverse := (← real arguments[5]!).inv? bits |
        throwCoarse m!"roundoff_check: the divisor `{arguments[5]!}` is not separated from zero"
      return (← real arguments[4]!).mul inverse bits
  | some ``Neg.neg, 3 => return (← real arguments[2]!).neg
  | some ``Inv.inv, 3 =>
      let some inverse := (← real arguments[2]!).inv? bits |
        throwCoarse m!"roundoff_check: `{arguments[2]!}` is not separated from zero"
      return inverse
  | some ``abs, 4 => return (← real arguments[3]!).abs
  | some ``Max.max, 4 => return (← real arguments[2]!).max (← real arguments[3]!)
  | some ``Min.min, 4 => return (← real arguments[2]!).min (← real arguments[3]!)
  | some ``Real.sqrt, 1 => return (← real arguments[0]!).sqrt bits
  | some ``Real.exp, 1 => return (← real arguments[0]!).exp bits
  | some ``Real.log, 1 =>
      let argument ← real arguments[0]!
      let some result := argument.log? bits |
        let message :=
          m!"roundoff_check: the argument `{arguments[0]!}` of a logarithm is not above zero"
        if 0 < argument.upper then throwCoarse message else throwError message
      return result
  | some ``HPow.hPow, 6 =>
      let base ← real arguments[4]!
      let exponentType ← whnfR arguments[1]!
      let exponent ← if exponentType.isConstOf ``Nat then do
          let some n ← natural? arguments[5]! | fail
          pure (n : Int)
        else if exponentType.isConstOf ``Int then integer arguments[5]!
        else do
          let value ← real arguments[5]!
          unless value.isPoint && value.lower.den == 1 do fail
          pure value.lower.num
      if exponent ≥ 0 then return base.pow exponent.toNat bits
      let some inverse := (base.pow (-exponent).toNat bits).inv? bits |
        throwCoarse m!"roundoff_check: the base `{arguments[4]!}` of a negative power is not \
          separated from zero"
      return inverse
  | some ``OfNat.ofNat, 3 =>
      let some n := arguments[1]!.rawNatLit? <|> arguments[1]!.nat? | fail
      return .point n
  | some ``OfScientific.ofScientific, 5 =>
      decoded term (← mkAppM ``some #[← mkAppOptM ``OfScientific.ofScientific
        #[q(ℚ), none, arguments[2]!, arguments[3]!, arguments[4]!]])
  | some ``Nat.cast, 3 | some ``NatCast.natCast, 3 =>
      if let some n ← literal? arguments[2]! then return .point n
      decoded term (← mkAppM ``some #[← mkAppOptM ``Nat.cast #[q(ℚ), none, arguments[2]!]])
  | some ``Int.cast, 3 | some ``IntCast.intCast, 3 =>
      -- An integer that a real value determines, such as the mantissa of a rounding.
      if mentionsReal arguments[2]! then return .point (← integer arguments[2]!)
      decoded term (← mkAppM ``some #[← mkAppOptM ``Int.cast #[q(ℚ), none, arguments[2]!]])
  | some ``Rat.cast, 3 | some ``RatCast.ratCast, 3 =>
      decoded term (← mkAppM ``some #[arguments[2]!])
  | some ``ExecFloat.Binary.toReal, _ =>
      decoded term (← mkAppM ``ExecFloat.Binary.toRat? #[arguments.back!])
  | some ``Model.toReal, _ => decoded term (← mkAppM ``Model.toRat? #[arguments.back!])
  | some ``FloatLib.Floats.Formats.Flocq.ulp, 4 =>
      -- The spacing of the grid at the argument, which Flocq defines through a real logarithm.
      let base := (← integer
        (← mkAppM ``Int.ofNat #[← mkAppM ``Radix.base #[arguments[0]!]])).toNat
      spacings integer base arguments[1]! (← real arguments[3]!).abs
  | some ``Finset.sum, 5 =>
      -- A sum over every index of `Fin n`, or over `Finset.range n`.
      let some indices ← indices? arguments[0]! arguments[3]! | fail
      let mut total := Range.point 0
      for index in indices do
        total := total.add (← real (mkApp arguments[4]! index)) bits
      return total
  | some ``List.foldl, 5 => return ← real (← fold term)
  | some ``Prod.fst, 3 => return ← real ((← pair arguments[2]!).getArg! 2)
  | some ``Prod.snd, 3 => return ← real ((← pair arguments[2]!).getArg! 3)
  | _, _ =>
      if let .proj ``Prod index inner := term then
        return ← real ((← pair inner).getArg! (index + 2))
      -- Any other term is read through one step of its definition.
      let next ← whnfCore term
      if next != term then return ← real next
      let some unfolded ← unfoldDefinition? term | fail
      real unfolded

end

/-- The first of the closed propositions `conditions` that does not hold, or that `premise` does
not settle at any precision (`precisions`), with its verdict: `some false`, or `none` when it is
not settled. `none` when every one holds. -/
def unmet? (conditions : Array Lean.Expr) : MetaM (Option (Lean.Expr × Option Bool)) := do
  for condition in conditions do
    let mut verdict := none
    for bits in precisions do
      let (result, memo) ← try (premise condition).run { bits } catch _ => pure (none, {})
      verdict := result
      unless result.isNone && memo.coarse do break
    unless verdict == some true do return some (condition, verdict)
  return none

/-- The values of a bound at one input. -/
structure Values where
  /-- An enclosure of the computed value, or `none` when it is not finite. -/
  computed : Option Range
  /-- The reference. -/
  reference : Range
  /-- The bound: `relative * |reference| + absolute`, or the absolute error. -/
  bound : Range
  deriving Inhabited

/-- An enclosure of the error of the computed value against the reference. -/
def Values.error? (values : Values) : Option Range :=
  values.computed.map fun value => (value.sub values.reference).abs

/-- The ends of the enclosures, which order the values of tied cases. -/
def Values.key (values : Values) : List ℚ :=
  (values.computed.elim [0, 0, 0] fun computed => [1, computed.lower, computed.upper]) ++
    [values.reference.lower, values.reference.upper, values.bound.lower, values.bound.upper]

/-- What a generated statement bounds at one input. -/
structure Outcome extends Values where
  /-- The premises that hold, that do not hold, and that the evaluation does not settle. -/
  premises : Nat × Nat × Nat
  /-- A premise that does not hold. -/
  failed? : Option Lean.Expr := none
  /-- Why the values could not be evaluated, at an input where a premise does not hold. -/
  unevaluated? : Option MessageData := none
  /-- Whether the evaluation does not settle which of several cases of the statement the input
  selects, so that the outcome is that of the case with the larger bound over magnitude. -/
  undecided : Bool := false
  /-- The values of the cases that share the larger bound over magnitude, if they differ. -/
  tied : Array Values := #[]
  /-- Whether a premise that the evaluation does not settle is left open by an enclosure too wide
  at this precision (`Memo.coarse`), so that a higher precision may settle it. -/
  coarse : Bool := false

/-- What the bound of a statement says about the sign of the result at one input. -/
inductive Verdict where
  /-- The bound is zero: the computed value is the reference. -/
  | exact
  /-- The bound is below the magnitude of the reference: the result has the reference's sign. -/
  | fixes
  /-- The bound is at least the magnitude of the reference and is not zero: the result may have
  either sign. -/
  | cancels
  /-- The enclosures do not settle which of these holds. -/
  | unsettled
  deriving BEq

/-- The magnitude that the reference has at least. -/
def Outcome.magnitude (outcome : Outcome) : ℚ := outcome.reference.abs.lower

/-- What the bound says about the sign of the result, from the enclosures of the bound and of the
reference. -/
def Outcome.verdict (outcome : Outcome) : Verdict :=
  if outcome.bound.upper ≤ 0 then .exact
  else if outcome.bound.upper < outcome.magnitude then .fixes
  else if 0 < outcome.bound.lower && outcome.reference.abs.upper ≤ outcome.bound.lower then
    .cancels
  else .unsettled

/-- The bound over the magnitude of the reference: zero for an exact bound, and `none` for a
reference that may be zero, over which the bound has no ratio. -/
def Outcome.ratio? (outcome : Outcome) : Option ℚ :=
  if outcome.verdict == .exact then some 0
  else if outcome.magnitude == 0 then none
  else some (outcome.bound.upper / outcome.magnitude)

/-- Whether `other` comes after `outcome` in the order of the inputs of a report: by the bound
over the magnitude of the reference (`ratio?`), a reference that may be zero after every ratio,
and two such references by their bounds. -/
def Outcome.below (outcome other : Outcome) : Bool :=
  match outcome.ratio?, other.ratio? with
  | some first, some second => first < second
  | some _, none => true
  | none, some _ => false
  | none, none => outcome.bound.upper < other.bound.upper

/-- Whether the report of the outcome is settled: a premise does not hold, or the verdict is not
`unsettled`, the case is decided, no premise is left open by an enclosure too wide at this
precision, and the enclosures give the values to the printed digits (`Range.tight`). -/
def Outcome.settled (outcome : Outcome) : Bool :=
  outcome.failed?.isSome ||
    (!outcome.undecided && !outcome.coarse && outcome.verdict != .unsettled &&
      outcome.reference.tight && outcome.bound.tight && outcome.computed.all (·.tight) &&
      outcome.error?.all (·.tight))

/-- What the evaluation gives for one bound of a statement. A statement that concludes one bound
has one part, and a conjunction of bounds one for each. -/
structure Part where
  /-- The place of the bound: the indices of the conjuncts that lead to it, without trailing zeros.
  The two cases of a branch have the same places, since one bound of each is read at an input. -/
  key : List Nat := []
  /-- What the bound says at the input, or why it has no value there. -/
  result : Except Exception Outcome
  deriving Inhabited

/-- The outcome of two cases that share their bound over magnitude, with the values of both. -/
def Outcome.tie (outcome other : Outcome) : Outcome :=
  let place (outcome : Outcome) : List ℚ := outcome.key ++
    [outcome.premises.1, outcome.premises.2.1, outcome.premises.2.2].map (Nat.cast (R := ℚ))
  let cases (outcome : Outcome) : Array Values :=
    if outcome.tied.isEmpty then #[outcome.toValues] else outcome.tied
  let all := (cases outcome ++ cases other).qsort fun first second => first.key < second.key
  let distinct := all.foldl (init := #[]) fun kept values =>
    if kept.back?.any (·.key == values.key) then kept else kept.push values
  { (if place other < place outcome then other else outcome) with
    tied := if distinct.size > 1 then distinct else #[] }

/-- The part of two cases at one place when either may apply: the one with the larger bound over
magnitude, both where neither is larger, and an error where one of them has no value. -/
def Part.worse (first second : Part) : Part :=
  match first.result, second.result with
  | .ok outcome, .ok other =>
      if outcome.below other then second
      else if other.below outcome then first
      else { first with result := .ok (outcome.tie other) }
  | .error _, _ => first
  | _, .error _ => second

/-- Whether the statement `term` is a distance `|value - reference| ≤ bound`. -/
def isDistanceBound (term : Lean.Expr) : Bool :=
  term.isAppOfArity ``LE.le 4 && (term.getArg! 2).isAppOf ``abs &&
    (term.getArg! 2).appArg!.isAppOfArity ``HSub.hSub 6

/-- Whether the conjunct `term` of a conclusion states a bound on the result, under its premises.
An existential statement, as a backward-error one, bounds perturbations of the inputs. -/
partial def concludesBound (term : Lean.Expr) : Bool :=
  if let .forallE _ _ body _ := term then concludesBound body
  else if let some (left, right) := term.and? then concludesBound left || concludesBound right
  else !term.isAppOf ``Exists &&
    (term.find? fun part => part.isAppOfArity ``MixedError 4 || isDistanceBound part).isSome

/-- The two cases `condition → left` and `¬condition → right` of a branch that `statement` is the
conjunction of, in either order, as the closed and backward commands state a branch that binds the
proof of its condition. -/
def cases? (statement : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let some (left, right) := statement.and? | return none
  let (left, right) := (← whnfCore left, ← whnfCore right)
  let .forallE _ condition _ _ := left | return none
  let .forallE _ negated _ _ := right | return none
  unless (← isProp condition) && (← isProp negated) do return none
  let opposite ← withReducible <|
    isDefEq negated (mkNot condition) <||> isDefEq condition (mkNot negated)
  return if opposite then some (left, right) else none

/-- The conjuncts of `statement` in order, with the two cases of a branch (`cases?`) as one. -/
partial def conjuncts (statement : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let statement ← whnfCore (← zetaReduce (← instantiateMVars statement))
  let some (left, right) := statement.and? | return #[statement]
  if (← cases? statement).isSome then return #[statement]
  return (← conjuncts left) ++ (← conjuncts right)

/-- Evaluate the statement `statement` of a generated theorem at closed inputs: its premises, the
case of a `match` or branch that the inputs select, and the bounds it concludes, one part for each.
A conjunct that states no bound beside one that does has no part: the finiteness of the output is
passed over, and any other is counted (`Memo.unread`). Each conjunct has its own premises, and an
evaluation that fails is the error of its part. Where the evaluation does not settle which case
applies, every case that may apply is evaluated, a case is left out where its computed value
misses a bound whose premises within the case all hold there, since the statement holds, and the
outcome is that of the remaining case with the larger bound over magnitude (`Part.worse`). Where a
premise does not hold, the values that cannot be evaluated are left out. `coarse` records that a
premise met so far is left open by an enclosure too wide at this precision (`Outcome.coarse`). -/
partial def outcomes (statement : Lean.Expr) (assumptions : List Lean.Expr := [])
    (premises : Nat × Nat × Nat := (0, 0, 0)) (failed? : Option Lean.Expr := none)
    (coarse : Bool := false) : EvalM (Array Part) := do
  let count (verdict : Option Bool) : Nat × Nat × Nat := match verdict with
    | some true => (premises.1 + 1, premises.2.1, premises.2.2)
    | some false => (premises.1, premises.2.1 + 1, premises.2.2)
    | none => (premises.1, premises.2.1, premises.2.2 + 1)
  -- A premise, and whether one met so far is left open by an enclosure too wide at this precision.
  let judge (condition : Lean.Expr) : EvalM (Option Bool × Bool) := do
    modify ({ · with coarse := false })
    let verdict ← premise condition
    return (verdict, coarse || (verdict.isNone && (← get).coarse))
  if let first :: rest := assumptions then
    let (verdict, coarse) ← judge first
    let failed? := if verdict == some false then failed? <|> some first else failed?
    return ← outcomes statement rest (count verdict) failed? coarse
  let statement ← whnfCore (← zetaReduce (← instantiateMVars statement))
  if let .forallE _ domain body _ := statement then
    unless ← isProp domain do
      throwError "roundoff_check: the statement still takes an argument of type `{domain}`"
    let (verdict, coarse) ← judge domain
    let failed? := if verdict == some false then failed? <|> some domain else failed?
    return ← outcomes (body.instantiate1 (assumed domain)) [] (count verdict) failed? coarse
  if let some (left, right) ← cases? statement then
    let mut unsettled := #[]
    for side in [left, right] do
      let .forallE _ condition _ _ := side | continue
      let guard ← premise condition
      if guard == some true then return ← outcomes side [] premises failed? coarse
      if guard.isNone then unsettled := unsettled.push side
    let candidates ← unsettled.mapM fun side => outcomes side [] premises failed? coarse
    -- A case whose computed value misses a bound cannot apply, since the statement holds, when
    -- every premise of that bound holds but the condition of the case: none fails, and none is
    -- left open beyond those met before the case and its condition.
    let violated (outcome : Outcome) : Bool :=
      outcome.failed?.isNone && outcome.premises.2.2 ≤ premises.2.2 + 1 &&
        outcome.error?.any (outcome.bound.upper < ·.lower)
    let consistent := candidates.filter (·.all fun part => match part.result with
      | .ok outcome => !violated outcome
      | .error _ => true)
    let pool := if consistent.isEmpty then candidates else consistent
    if pool.isEmpty then
      throwError "roundoff_check: no case of `{statement}` applies at these inputs"
    let mut parts : Array Part := #[]
    for part in pool.flatten do
      match parts.findIdx? (·.key == part.key) with
      | some index => parts := parts.modify index (·.worse part)
      | none => parts := parts.push part
    return parts.map fun part => { part with
      result := part.result.map fun outcome =>
        { outcome with undecided := outcome.undecided || pool.size > 1 } }
  if statement.and?.isSome then
    let stated := (← conjuncts statement).filter (!isFiniteness ·)
    let bounds := stated.filter concludesBound
    if bounds.isEmpty then
      -- The evaluation of a conjunct says why it states no bound.
      let some first := stated[0]? | throwError "roundoff_check: `{statement}` states no bound"
      return ← outcomes first [] premises failed? coarse
    modify fun memo => { memo with unread := memo.unread + (stated.size - bounds.size) }
    if let #[bound] := bounds then return ← outcomes bound [] premises failed? coarse
    let mut parts := #[]
    for bound in bounds, index in [0:bounds.size] do
      let found ← try outcomes bound [] premises failed? coarse
        catch error => pure #[{ result := .error error }]
      parts := parts ++ found.map fun part =>
        { part with key := ((index :: part.key).reverse.dropWhile (· == 0)).reverse }
    return parts
  let computedOf (actual : Lean.Expr) : EvalM (Option Range) := do
    let value := actual.getAppArgs.back?.getD actual
    if actual.isAppOf ``ExecFloat.Binary.toReal then
      return (← rational actual (← mkAppM ``ExecFloat.Binary.toRat? #[value])).map .point
    else if actual.isAppOf ``Model.toReal then
      return (← rational actual (← mkAppM ``Model.toRat? #[value])).map .point
    else
      return some (← real actual)
  let bits := (← get).bits
  let values : EvalM Outcome := do
    if statement.isAppOfArity ``MixedError 4 then
      let reference ← real (statement.getArg! 1)
      let relative ← real (statement.getArg! 2)
      let absolute ← real (statement.getArg! 3)
      return { computed := ← computedOf (statement.getArg! 0), reference, premises, failed?
               coarse, bound := (relative.mul reference.abs bits).add absolute bits }
    if isDistanceBound statement then
      let difference := (statement.getArg! 2).appArg!
      return { computed := ← computedOf (difference.getArg! 4), premises, failed?, coarse
               reference := ← real (difference.getArg! 5), bound := ← real (statement.getArg! 3) }
    if statement.isAppOf ``Exists then
      throwError "roundoff_check: a backward-error statement bounds perturbations of the inputs, \
        not the result; check the mixed or the closed theorem of the computation"
    throwError "roundoff_check: `{statement}` states no bound"
  -- Where a premise does not hold, the theorem says nothing, also where its values have none.
  let outcome ← if failed?.isNone then values else
    try values catch error =>
      pure { computed := none, reference := .point 0, bound := .point 0, premises, failed?
             coarse, unevaluated? := some error.toMessageData }
  return #[{ result := .ok outcome }]

/-! ## The report -/

/-- An enclosure `ratio` of the ratio of a bound to the magnitude of a reference, whose upper end
is below one, as a report states it: where it is tight (`Range.tight`), its value to three
significant digits, rounded to nearest, where these are below one, and otherwise as a ratio
between `9.99e-1` and one; where it is wide, its two ends rounded outward (`Range.text`). -/
def ratioText (ratio : Range) : String :=
  if !ratio.tight then s!"bound / |reference| is {ratio.text 3}"
  else if (Util.significantDigits ratio.lower 3).2 < 0 then
    s!"bound / |reference| = {format ratio.lower 3}"
  else "bound / |reference| is between 9.99e-1 and 1"

/-- What the evaluated inputs show for one part of the conclusion (`Part`). -/
structure Tally where
  /-- The number of inputs at which the part is evaluated. -/
  evaluated : Nat := 0
  /-- The number of those at which the bound is at least the magnitude of the reference. -/
  cancelling : Nat := 0
  /-- The number of those at which the enclosures do not settle whether it is. -/
  unsettled : Nat := 0
  /-- Whether a premise is not evaluated at one of them. -/
  uncheckedPremises : Bool := false
  /-- The outcome with the largest bound over magnitude, its precision and its sampled inputs. -/
  worst? : Option (Outcome × Nat × Array (Name × Lean.Expr)) := none
  /-- The errors of the evaluations that fail. -/
  errors : Array String := #[]
  /-- The number of sampled inputs left out because a premise does not hold. -/
  missed : Nat := 0
  /-- The first such premise. -/
  excluded? : Option Lean.Expr := none
  deriving Inhabited

/-- The tally with an input left out because `condition` does not hold there. -/
def Tally.miss (tally : Tally) (condition : Option Lean.Expr) : Tally :=
  { tally with missed := tally.missed + 1, excluded? := tally.excluded? <|> condition }

/-- The tally with one more evaluated input: its outcome at the precision `bits`, and its sampled
values `inputs`. -/
def Tally.record (tally : Tally) (outcome : Outcome) (bits : Nat)
    (inputs : Array (Name × Lean.Expr)) : Tally :=
  { tally with
    evaluated := tally.evaluated + 1
    uncheckedPremises := tally.uncheckedPremises || outcome.premises.2.2 != 0
    cancelling := tally.cancelling + if outcome.verdict == .cancels then 1 else 0
    unsettled := tally.unsettled + if outcome.verdict == .unsettled then 1 else 0
    worst? := if tally.worst?.all (·.1.below outcome) then some (outcome, bits, inputs)
      else tally.worst? }

/-- The report of a tally with `count` inputs asked for, and whether it is a warning. The message
starts with `heading` and calls what states the bound `subject`; `unread` conjuncts of the
conclusion state no bound. Where no input is evaluated, the reason. -/
def Tally.report (tally : Tally) (count unread : Nat) (heading subject : String) :
    Except MessageData (MessageData × Bool) := do
  let some (outcome, bits, inputs) := tally.worst? | do
    if let some failed := tally.excluded? then
      throw m!"roundoff_check: {heading}none of the {tally.missed} sampled inputs meets the \
        premises of the theorem and of the builders of its inputs, such as{indentExpr failed}\n\
        give inputs that do"
    throw m!"roundoff_check: {heading}no input could be evaluated: {tally.errors[0]?.getD ""}"
  let mut report := m!"{heading}evaluated at {tally.evaluated} \
    input{if tally.evaluated == 1 then "" else "s"}"
  unless tally.missed == 0 do
    report := report ++ m!" ({tally.missed} more sampled inputs miss a premise)"
  unless tally.errors.isEmpty do
    report := report ++ m!" ({tally.errors.size} more failed: {tally.errors[0]!})"
  unless inputs.isEmpty do
    report := report ++ m!"; the largest bound over magnitude is at"
    for (name, value) in inputs do
      report := report ++ m!"\n  {name} := {display value}"
  if let some reason := outcome.unevaluated? then
    report := report ++ m!"\n  values          not evaluated: {reason}"
  else
    -- one text for every tied case where they agree, and otherwise one for each, in one order
    let cases := if outcome.tied.isEmpty then #[outcome.toValues] else outcome.tied
    let shown (text : Values → String) : String :=
      let texts := cases.map text
      if texts.all (· == texts[0]!) then texts[0]! else " or ".intercalate texts.toList
    let computed := shown fun values => values.computed.elim "not finite" fun value =>
      if value.isPoint then format value.lower 8 else s!"{value.text 8} (enclosed)"
    let reference := shown fun values =>
      s!"{values.reference.text 8} ({if values.reference.isPoint then "exact" else "enclosed"})"
    report := report ++ m!"\n  computed value  {computed}\n  reference       {reference}"
    if cases.any (·.computed.isSome) then
      let error := shown fun values => values.error?.elim "not finite" fun error =>
        if error.tight then format error.upper
        else s!"at most {format error.upper (up := some true)}"
      report := report ++ m!"\n  error           {error}"
    let bound := shown fun values =>
      let ratio := (values.error?.filter fun error =>
        error.tight && values.bound.tight && error.upper != 0).elim "" fun error =>
          s!" (bound / error = {format (values.bound.upper / error.upper) 3})"
      s!"{values.bound.text 4 (upper := true)}{ratio}"
    report := report ++ m!"\n  bound           {bound}"
  let (hold, fail, unsettledPremises) := outcome.premises
  report := report ++
    m!"\n  premises        {hold} hold, {fail} do not, {unsettledPremises} not evaluated"
  if let some failed := outcome.failed? then
    report := report ++ m!"\n  this premise does not hold, so {subject} says nothing \
      here:{indentExpr failed}"
  if outcome.undecided then
    report := report ++ m!"\n  The evaluation does not settle which case of the statement \
      applies here, and reports {if outcome.tied.isEmpty then "the case" else "every case"} with \
      the larger bound over magnitude."
  unless unread == 0 do
    report := report ++ m!"\n  {unread} more conjunct{if unread == 1 then "" else "s"} of the \
      conclusion state{if unread == 1 then "s" else ""} no bound on the result, and the command \
      does not read {if unread == 1 then "it" else "them"}."
  let note := "This is a report at the inputs above, not a proof."
  let extentOf (found : Nat) : String :=
    if count == 1 then "" else s!" at {found} of {tally.evaluated} inputs"
  if outcome.failed?.isSome then
    return (m!"{report}\n  {note}", true)
  else match outcome.verdict with
  | .cancels =>
      let magnitude := format outcome.magnitude (up := some false)
      return (m!"{report}\n  The bound is at least the magnitude {magnitude} of the \
        reference{extentOf tally.cancelling}: there {subject} does not fix the sign of the \
        result.\n  {note}", true)
  | .unsettled =>
      return (m!"{report}\n  The enclosures of the bound and of the reference do not \
        settle whether the bound is below the magnitude of the \
          reference{extentOf tally.unsettled}, \
        even with {bits} bits.\n  {note}", true)
  | .exact | .fixes =>
      let extent := if count != 1 then " at every evaluated input satisfying the premises"
        else if tally.uncheckedPremises then " where the premises hold" else ""
      let verdict := if outcome.verdict == .exact then
          s!"the bound is zero: {subject} fixes the result itself{extent}."
        else
          -- The quotient of the enclosures, by a magnitude that is at least `outcome.magnitude`,
          -- which is above the bound and so positive here.
          let magnitude := outcome.reference.abs
          let lower := outcome.bound.lower
          let ratio : Range := ⟨lower / if 0 ≤ lower then magnitude.upper else magnitude.lower,
            outcome.bound.upper / magnitude.lower⟩
          s!"{ratioText ratio}: the bound fixes the sign of the result{extent}."
      return (m!"{report}\n  {verdict}\n  {note}", false)

end Check

/-- `#roundoff_check theorem` evaluates the bound of a generated theorem at inputs and reports
whether it is useful there.

The theorem is a term: a generated theorem, or one applied to some of its arguments, as in
`#roundoff_check dot_mixed x₀ y₀`. Arguments that are not given are sampled, twenty times unless
`(samples := k)` says otherwise, from `(seed := s)`; a sampled input that misses a premise the
command can evaluate is left out. A floating-point argument is a seven-digit
decimal between `1e-4` and `1e3` in magnitude, of either sign, a natural number is `(size := n)`,
four by default, a Boolean is drawn, an option is `none` or `some` of a sampled value, and a
pair, a function on `Fin n`, a list, an array or a record of data has sampled parts; an option
is `none` where no value of its payload type is sampled, as for `Option (Fin 0)`. A container of
another library is sampled through the builders that library registers (`Extension.samples`).
The premises a builder takes are evaluated at its sampled arguments before the program runs: an
input where one does not hold is left out too, and one where the evaluation does not settle one
fails. A statement about every format is checked in `(carrier := T)`, binary32 by default.

At each input the command runs the program, evaluates the reference and the budgets of the
statement, and reports the error, the bound and the bound over the magnitude of the reference. It
warns when the bound is at least that magnitude and is not zero: there the theorem does not fix
the sign of the result, which is what cancellation does to a bound. A zero bound fixes the result
itself. Premises are assumed, and the report says which of them hold at the input; where one does
not, the theorem says nothing, and the report names it. A conclusion that is a conjunction of
bounds has one report for each bound, at the input where that bound is largest against its
reference. The two cases of a branch, `c → _` and `¬c → _`, are one bound; where the evaluation
does not settle `c`, a case is left out only where its computed value misses a bound whose other
premises hold there. A conjunct that states no bound on the result has no report beside one that
does: the finiteness of the output is passed over, and the reports count any other.

The values are exact rationals as long as they are short, as decoded binary values are at any
magnitude, and otherwise enclosures rounded outward to 320 significant bits; square roots and
exponentials are enclosed to the same relative precision, and logarithms on a grid of 320
fractional bits. Where these enclosures do not decide the warning, the printed digits or a
premise, or are too wide for the evaluation to go on, as for an integer rounding they do not
determine or a divisor they do not separate from zero, the statement is evaluated again with 1280
and 5120 bits. An error is reported only where no precision completes the evaluation, and a
precision that exceeds the heartbeats keeps the report of the one before. A value whose enclosure
is still wide is printed as its enclosure, and so is the ratio of the bound to the magnitude of the
reference; a bound is printed rounded up. A warning says when the enclosures do not decide
whether the bound is below the magnitude of the reference. The command reports. It proves
nothing, and nothing depends on it. -/
syntax (name := roundoffCheck) "#roundoff_check"
  (atomic(" (" &"samples") " := " num ")")? (atomic(" (" &"seed") " := " num ")")?
  (atomic(" (" &"size") " := " num ")")? (atomic(" (" &"carrier") " := " term ")")?
  ppSpace term : command

@[command_elab roundoffCheck, inherit_doc roundoffCheck]
def elabRoundoffCheck : CommandElab := fun stx => do
  let applied : Term := ⟨stx[5]⟩
  let option (index : Nat) : Option Syntax :=
    if stx[index].isNone then none else some stx[index][3]
  let samples? := (option 1).bind (·.isNatLit?)
  let seed := ((option 2).bind (·.isNatLit?)).getD 20261116
  let size := ((option 3).bind (·.isNatLit?)).getD 4
  liftTermElabM do
    let carrier ← match option 4 with
      | some carrier => Term.elabType carrier
      | none => pure (mkConst ``FloatLib.Floats.Binary32)
    -- A theorem alone keeps all its arguments; an applied one fixes its implicit ones.
    let term ← if applied.raw.isIdent then `(@$applied) else pure applied
    let proof ← Term.elabTerm term none
    Term.synthesizeSyntheticMVarsNoPostponing
    let type ← instantiateMVars (← inferType proof)
    let bounds (term : Lean.Expr) : Bool := term.isAppOfArity ``MixedError 4 ||
      (term.isAppOfArity ``LE.le 4 && (term.getArg! 2).isAppOf ``abs)
    if (type.find? bounds).isNone then
      throwError "roundoff_check: `{applied}` states no bound. The command reads a conclusion \
        `|value - reference| ≤ bound` or `MixedError value reference relative absolute`, as \
        `roundoff theorem`, `roundoff mixed theorem` and `roundoff closed theorem` generate."
    let sampling : Check.Sampling := { size, carrier }
    -- Whether an argument is left to sample decides the number of inputs.
    let ((_, _, first), _) ← withoutModifyingState
      ((Check.instantiate sampling type).run (mkStdGen seed))
    let count := if first.isEmpty then 1 else samples?.getD 20
    let mut generator := mkStdGen seed
    -- The tally of each part of the conclusion by its place, and that of the inputs that are left
    -- out or fail before the parts are known.
    let mut tallies : Array (List Nat × Check.Tally) := #[]
    let mut shared : Check.Tally := {}
    let mut unread := 0
    -- The programs compiled at one input stay in the environment for the inputs after it.
    let initial ← getEnv
    let programs? ← if count == 1 then pure none else some <$> IO.mkRef {}
    let restore (saved : Term.SavedState) : TermElabM Unit := do
      let environment ← getEnv
      saved.restore
      setEnv environment
    try
      for _ in [0:count] do
        let saved ← saveState
        -- Each input has the heartbeats of a command to itself.
        let ((statement, premises, inputs), next) ← withCurrHeartbeats
          ((Check.instantiate sampling type).run generator)
        generator := next
        try
          let mut sampled := #[]
          let mut conditions := #[]
          for (_, value) in inputs do
            let value ← instantiateMVars value
            sampled := Check.scalars value sampled
            conditions := conditions ++ Check.placeholders value
          -- A value that a builder makes exists where the premises of the builder hold at its
          -- sampled arguments, so these are evaluated before the program runs. An input where one
          -- does not hold is left out, as one that misses a premise of the theorem is, and one
          -- where the evaluation does not settle it fails.
          if let some (condition, verdict) ← Check.unmet? conditions then
            unless verdict == some false do
              throwError "roundoff_check: the evaluation does not settle the premise\
                {indentExpr condition}\nof a builder of the sampled input"
            shared := shared.miss condition
            restore saved
            continue
          -- The statement is evaluated at higher precisions until its report is settled. The
          -- decoded values and the decisions that were run carry over. An evaluation that fails,
          -- as one does where an enclosure is too wide to determine an integer or to separate a
          -- divisor from zero, is unsettled too: the last outcome of a part that completes is
          -- reported, and the error where none does. One that exceeds the heartbeats ends the
          -- schedule, since a higher precision costs more.
          let mut memo : Check.Memo := { sampled, programs? }
          let mut parts : Array (Check.Part × Nat) := #[]
          let mut failure? : Option Exception := none
          for bits in Check.precisions do
            let attempt : Except Exception (Array Check.Part × Check.Memo) ← tryCatchRuntimeEx
              (Except.ok <$> withCurrHeartbeats ((Check.outcomes statement premises.toList).run
                { memo with bits, ranges := #[], unread := 0, coarse := false }))
              (fun error => pure (Except.error error))
            match attempt with
            | .ok (found, next) =>
                memo := next
                unread := max unread next.unread
                -- An outcome stays where a higher precision fails, and a part of a case that the
                -- higher precision rules out goes.
                let earlier := parts
                parts := found.map fun part =>
                  match earlier.find? (·.1.key == part.key) with
                  | some known => if part.result.isOk || !known.1.result.isOk then (part, bits)
                      else known
                  | none => (part, bits)
                if found.all (·.result.toOption.any (·.settled)) then break
            | .error error =>
                failure? := some error
                if error.isRuntime then break
          if parts.isEmpty then
            if let some error := failure? then throw error else continue
          let values ← inputs.mapM fun (name, value) => return (name, ← instantiateMVars value)
          for (part, bits) in parts do
            let index ← match tallies.findIdx? (·.1 == part.key) with
              | some index => pure index
              | none =>
                  tallies := tallies.push (part.key, {})
                  pure (tallies.size - 1)
            let tally := tallies[index]!.2
            let tally ← match part.result with
              | .error error =>
                  let reason ← error.toMessageData.toString
                  pure { tally with errors := tally.errors.push reason }
              -- A sampled input that misses a premise is not an input of the theorem.
              | .ok outcome =>
                  if outcome.failed?.isSome && !inputs.isEmpty then
                    pure (tally.miss outcome.failed?)
                  else pure (tally.record outcome bits values)
            tallies := tallies.set! index (part.key, tally)
        catch error =>
          let reason ← error.toMessageData.toString
          shared := { shared with errors := shared.errors.push reason }
        restore saved
    finally
      setEnv initial
    let parts := tallies.qsort fun first second => first.1 < second.1
    let parts := if parts.isEmpty then #[([], {})] else parts
    -- An input left out or failed before its parts are known counts for each of them.
    let parts := parts.map fun (_, tally) => { tally with
      missed := tally.missed + shared.missed, excluded? := tally.excluded? <|> shared.excluded?
      errors := tally.errors ++ shared.errors }
    let reported := parts.any (·.worst?.isSome)
    for tally in parts, index in [1:parts.size + 1] do
      let (heading, subject) := if parts.size == 1 then ("", "the theorem") else
        (s!"part {index} of {parts.size} of the conclusion: ", "this part of the theorem")
      match tally.report count unread heading subject with
      | .ok (report, true) => logWarning report
      | .ok (report, false) => logInfo report
      | .error reason => if reported then logWarning reason else logError reason

end FloatLib.Floats.Formats.BinaryInterchange.Roundoff
