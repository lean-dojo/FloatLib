/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import Lean.Elab.Command
public meta import Lean.Meta.Eval
public meta import FloatLib.Numerics.Enclosure.Expression.ElementaryTable
public import FloatLib.Floats.Formats.Flocq.Theory.Special.FTZ
public import FloatLib.Tactic.Roundoff.Backward -- shake: keep (public reexport)

/-!
# Is a generated bound useful at an input?

A bound `|computed - reference| ≤ relative * |reference| + absolute` holds for every input that
meets its premises, and still says nothing where it is as large as the reference: there the
theorem does not even fix the sign of the result. That happens where the computation cancels, as
`1 / (1 + s) - 1` does for a small `s`, or a sum of terms `p * (log p - log q)` for `p` close to
`q`.

`#roundoff_check` evaluates a generated statement at inputs: those the command is given, and
sampled ones for the arguments it is not given. It runs the program on them, evaluates the
reference and the budgets of the statement, and reports the error, the bound and their ratio. It
warns where the bound is at least the magnitude of the reference.

Real values are enclosed by rational intervals, with the library's interval arithmetic
(`FloatLib.Numerics.Interval`). A value stays exact through field operations until its
denominator is long and its enclosure is rounded outward, and square roots, exponentials and
logarithms are enclosed. The half-ulp budgets of an absolute bound are read through the spacing
of the format's grid, and a branch on real values by their enclosures, with both branches
enclosed where these do not settle it. It is a report: the values come from interval arithmetic
and from running the program, the command proves nothing, and no generated theorem depends on
it.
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
logarithm on the same endpoints, and the rounding of a long endpoint is `Interval.dyadicDown` or
`Interval.dyadicUp`. -/

/-- The fractional bits that an endpoint keeps once it is rounded, which is also the grid of the
enclosures of the exponential, the logarithm and the square root. -/
def gridBits : Nat := 320

/-- The largest multiple of `2 ^ -bits` that is at most `q` (`Interval.dyadicDown`). -/
def floorTo (q : ℚ) (bits : Nat := gridBits) : ℚ :=
  Interval.dyadicDown bits q

/-- The least multiple of `2 ^ -bits` that is at least `q` (`Interval.dyadicUp`). -/
def ceilTo (q : ℚ) (bits : Nat := gridBits) : ℚ :=
  Interval.dyadicUp bits q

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

/-- The enclosure with endpoints rounded outward once they are long, so that a long evaluation
keeps short endpoints. An exact value with a short denominator stays exact. -/
def trim (range : Range) : Range :=
  if range.lower.den.log2 ≤ 2 * gridBits && range.upper.den.log2 ≤ 2 * gridBits then range
  else ⟨floorTo range.lower, ceilTo range.upper⟩

/-- The sum of two enclosures (`Interval.Exact.add`). -/
def add (a b : Range) : Range :=
  trim (ofInterval (Interval.Exact.add a.toInterval b.toInterval))

/-- The negation of an enclosure (`Interval.Exact.neg`). -/
def neg (a : Range) : Range := ofInterval (Interval.Exact.neg a.toInterval)

/-- The difference of two enclosures. -/
def sub (a b : Range) : Range := a.add b.neg

/-- The product of two enclosures (`Interval.Exact.mul`). -/
def mul (a b : Range) : Range :=
  trim (ofInterval (Interval.Exact.mul a.toInterval b.toInterval))

/-- The reciprocal of an enclosure that excludes zero (`Interval.inv?`). -/
def inv? (a : Range) : Option Range :=
  (Interval.inv? Interval.Internal.rationalOutwardRounding a.toInterval).map fun I =>
    trim (ofInterval I)

/-- The magnitude of an enclosure (`Interval.Exact.abs`). -/
def abs (a : Range) : Range := ofInterval (Interval.Exact.abs a.toInterval)

/-- The larger of two enclosures. -/
def max (a b : Range) : Range := ⟨Max.max a.lower b.lower, Max.max a.upper b.upper⟩

/-- The enclosure of a value that lies in one of two enclosures (`Interval.Exact.hull`). -/
def hull (a b : Range) : Range := ofInterval (Interval.Exact.hull a.toInterval b.toInterval)

/-- The smaller of two enclosures. -/
def min (a b : Range) : Range := ⟨Min.min a.lower b.lower, Min.min a.upper b.upper⟩

/-- A natural power of an enclosure (`Interval.Exact.powNat`). -/
def pow (a : Range) (n : Nat) : Range :=
  trim (ofInterval (Interval.Exact.powNat a.toInterval n))

/-- An enclosure of the square root, which is zero below zero as `Real.sqrt` is
(`Interval.Total.sqrt`). -/
def sqrt (a : Range) : Range :=
  trim (ofInterval (Interval.Total.sqrt a.toInterval gridBits))

/-- An enclosure of `exp q` on the grid of `gridBits` fractional bits, with Taylor degree 60
(`Enclosure.BinaryGrid.exp`). -/
def expSmall (q : ℚ) : Range :=
  ofInterval (Enclosure.BinaryGrid.exp q 60 gridBits)

/-- An enclosure of `exp q`. -/
def expPoint (q : ℚ) : Range := expSmall q

/-- An enclosure of the exponential of an enclosure. -/
def exp (a : Range) : Range :=
  ofInterval (Interval.monotoneBounds (fun q => (expPoint q).toInterval) a.toInterval)

/-- An enclosure of `2 * artanh z` for `|z| < 1`: the logarithm of `(1 + z) / (1 - z)` on the
grid of `gridBits` fractional bits, with series degree 160 (`Interval.gridLogBounds?`). -/
def twoArtanh (z : ℚ) : Range :=
  match Interval.gridLogBounds? (.point ((1 + z) / (1 - z))) 160 gridBits with
  | some I => ofInterval I
  | none => point 0

/-- The grid enclosure of `log q` for `0 < q`. Outside that domain the report keeps the
totalized `twoArtanh` convention, which evaluates the logarithm at `1` when `q = -1`. -/
def logPoint (q : ℚ) : Range :=
  if 0 < q then ofInterval (Enclosure.BinaryGrid.log q 160 gridBits)
  else twoArtanh ((q - 1) / (q + 1))

/-- An enclosure of the logarithm of an enclosure above zero. -/
def log? (a : Range) : Option Range :=
  if 0 < a.lower then
    some (ofInterval (Interval.monotoneBounds (fun q => (logPoint q).toInterval) a.toInterval))
  else none

end Range

/-- `q` in scientific notation with `digits` significant digits, rounded to nearest. -/
def format (q : ℚ) (digits : Nat := 4) : String := Id.run do
  if q == 0 then return "0"
  let negative := q < 0
  let magnitude := if negative then -q else q
  -- The decimal exponent `e` with `10 ^ e ≤ magnitude < 10 ^ (e + 1)`.
  let mut exponent : Int :=
    (toString magnitude.num.toNat).length - (toString magnitude.den).length
  let power (e : Int) : ℚ := if e ≥ 0 then (10 : ℚ) ^ e.toNat else 1 / (10 : ℚ) ^ (-e).toNat
  if power exponent > magnitude then exponent := exponent - 1
  if power (exponent + 1) ≤ magnitude then exponent := exponent + 1
  let scaled := magnitude / power exponent * (10 : ℚ) ^ (digits - 1)
  let mut mantissa := (Int.fdiv (2 * scaled.num + scaled.den) (2 * scaled.den)).toNat
  if mantissa ≥ 10 ^ digits then
    mantissa := mantissa / 10
    exponent := exponent + 1
  let text := toString mantissa
  let body := if digits ≤ 1 then text else s!"{text.take 1}.{text.drop 1}"
  let sign := if negative then "-" else ""
  return if exponent == 0 then s!"{sign}{body}" else s!"{sign}{body}e{exponent}"

/-! ## Evaluating a statement -/

/-- What the evaluation of one statement has computed: the rational values of the decoded
floating-point terms it ran, and the enclosures of the real values it has named (`named`). -/
structure Memo where
  /-- The rational value of each term that was run, `none` when it is not finite. -/
  values : Std.HashMap Lean.Expr (Option ℚ) := {}
  /-- The enclosures of the named real values, by number. -/
  ranges : Array Range := #[]
  /-- The scalars sampled for the statement (`scalars`), in their order. -/
  sampled : Array Lean.Expr := #[]
  /-- The programs that the command has compiled (`program`), by the function each one runs. A
  command that samples one input compiles none. -/
  programs? : Option (IO.Ref (Std.HashMap Lean.Expr Name)) := none

/-- The evaluation of one statement. -/
abbrev EvalM := StateRefT Memo MetaM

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

/-- The scalars that `sampleScalar` wrote in `term`, after those of `found`: the literals
`OfScientific.ofScientific _ _ _` and their negations, each once, in the order of the term. -/
partial def scalars (term : Lean.Expr) (found : Array Lean.Expr := #[]) : Array Lean.Expr :=
  let literal (term : Lean.Expr) : Bool := term.isAppOfArity ``OfScientific.ofScientific 5
  if literal term || (term.isAppOfArity ``Neg.neg 3 && literal term.appArg!) then
    if found.contains term then found else found.push term
  else match term with
    | .app function argument => scalars argument (scalars function found)
    | .lam _ domain body _ | .forallE _ domain body _ => scalars body (scalars domain found)
    | .letE _ type value body _ => scalars body (scalars value (scalars type found))
    | .mdata _ inner | .proj _ _ inner => scalars inner found
    | _ => found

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

/-- The truth of the closed proposition `condition`, decided by `decidable`, by running it. -/
def decide (condition decidable : Lean.Expr) : MetaM Bool := do
  let test := mkApp5 (mkConst ``ite [Level.one]) q(Option (Int × Nat)) condition decidable
    q(some ((1 : Int), (1 : Nat))) q((none : Option (Int × Nat)))
  return (← run test).isSome

/-- A proof placeholder for the proposition `type`: the evaluation runs programs and reads no
proof. -/
def assumed (type : Lean.Expr) : Lean.Expr := mkApp (mkConst ``lcProof) type

/-- The entries of the closed list `list`, in order. -/
partial def entries (list : Lean.Expr) (found : Array Lean.Expr := #[]) :
    MetaM (Array Lean.Expr) := do
  let list ← whnf list
  if list.isAppOfArity ``List.cons 3 then
    return ← entries (list.getArg! 2) (found.push (list.getArg! 1))
  if list.isAppOfArity ``List.nil 1 then return found
  throwError "roundoff_check: `{list}` is not a list of known entries"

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

/-- The exponent of the spacing at zero of the grid of the exponent function `fexp`, read off its
family: `some (some e)` when `Flocq.ulp β fexp 0 = β ^ e`, and `some none` when
`Flocq.ulp β fexp 0 = 0`.

* `Flocq.fixExp emin` and `Flocq.fltExp emin prec` give their least exponent `emin`
  (`Flocq.ulp_zero_fix`, `Flocq.ulp_zero_flt`).
* `Flocq.ftzExp emin prec` gives `Flocq.ftzThreshold emin prec`, written out as
  `emin + prec - 1` (`Flocq.ulp_zero_ftz`).
* `Flocq.flxExp prec` has no least exponent and gives `some none` (`Flocq.ulp_zero_flx`).

A definition that stands for one of these, as `Model.fexpOf` does, is unfolded. Any other
function gives `none`: no finite number of its values shows whether it has a least exponent. -/
partial def ulpZeroExponent? (fexp : Lean.Expr) (fuel : Nat := 8) :
    MetaM (Option (Option Lean.Expr)) := do
  let fexp := fexp.consumeMData.eta
  if fexp.isAppOfArity ``FloatLib.Floats.Formats.Flocq.fixExp 1 then
    return some (some fexp.appArg!)
  if fexp.isAppOfArity ``FloatLib.Floats.Formats.Flocq.fltExp 2 then
    return some (some (fexp.getArg! 0))
  if fexp.isAppOfArity ``FloatLib.Floats.Formats.Flocq.ftzExp 2 then
    let sum ← mkAppM ``HAdd.hAdd fexp.getAppArgs
    return some (some (← mkAppM ``HSub.hSub #[sum, toExpr (1 : Int)]))
  if fexp.isAppOfArity ``FloatLib.Floats.Formats.Flocq.flxExp 1 then return some none
  if fuel == 0 then return none
  let some unfolded ← unfoldDefinition? fexp | return none
  ulpZeroExponent? unfolded.headBeta (fuel - 1)

/-- The truth of `premise` at the inputs when it is a relation `a R b` of real values by `<`, `≤`,
`>`, `≥`, `=` or `≠`: `some (some true)` when `x R y` holds for every `x` in the enclosure that
`real` gives `a` and every `y` in that of `b`, `some (some false)` when it holds for none of them,
and `some none` otherwise or when `real` fails. `none` when `premise` is no such relation. -/
private def decideComparison? (real : Lean.Expr → EvalM Range) (premise : Lean.Expr) :
    EvalM (Option (Option Bool)) := do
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
        return some none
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
        return some none
      catch _ => return some none
  return none

/-- The one-point enclosure of the closed real term `value` at the rational that running `decode`,
a term of type `Option ℚ`, gives (`rational`); an error when it gives `none`, for a value that is
not finite. -/
private def decoded (value decode : Lean.Expr) : EvalM Range := do
  let some q ← rational value decode |
    throwError "roundoff_check: `{value}` is not finite at these inputs"
  return .point q

/-- The value of the closed natural number `term`, computed by running
`some (Int.ofNat term, 1)` (`run`), which throws when it cannot evaluate the term. -/
private def natural? (term : Lean.Expr) : MetaM (Option Nat) := do
  let some (n, _) ← run (← mkAppM ``some
    #[← mkAppM ``Prod.mk #[← mkAppM ``Int.ofNat #[term], q((1 : Nat))]]) | return none
  return some n.toNat

/-- `base ^ e` for the exponent `e = fexp (magnitude base q)` of the grid of the exponent function
`fexp` at `q ≠ 0`, and at `q = 0` for the least exponent `e` that the family of `fexp` states
(`ulpZeroExponent?`), with the exponents evaluated by `integer`; at `q = 0` the spacing is `0`
for a family that states no least exponent.
For `q ≥ 0` and the base `base` of `β`, this is the spacing `Flocq.ulp β fexp q`. An error at zero
when `ulpZeroExponent?` does not read the family of `fexp`, or when its least exponent is below
`-2 ^ 24`. -/
private def spacing (integer : Lean.Expr → EvalM Int) (base : Nat) (fexp : Lean.Expr) (q : ℚ) :
    EvalM ℚ := do
  if q == 0 then
    -- The spacing at zero is that of the least exponent, which the family states.
    match ← ulpZeroExponent? fexp with
    | some (some exponent) =>
        let least ← integer exponent
        if least < -(2 : Int) ^ 24 then
          throwError "roundoff_check: the spacing at zero of the grid of \
            `{fexp}` is `{base} ^ {least}`, which is too small to write out"
        return power base least
    | some none => return 0
    | none =>
        throwError "roundoff_check: no spacing at zero for the grid of \
          `{fexp}`: its exponent function is none of `Flocq.fixExp`, \
          `Flocq.flxExp`, `Flocq.fltExp` and `Flocq.ftzExp`"
  return power base (← integer (mkApp fexp (toExpr (magnitude base q))))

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
  if (condition.find? fun term => term.isConstOf ``Real).isSome then premise condition
  else some <$> decide condition decidable

/-- The integer value of the closed term `term`. An exponent of Flocq's grid, which is defined
through a real logarithm, is computed from the enclosure of its real argument, and any other term
is run. -/
partial def integer (term : Lean.Expr) : EvalM Int := do
  let term := (← instantiateMVars term).consumeMData.headBeta
  let arguments := term.getAppArgs
  match term.getAppFn.constName?, arguments.size with
  | some ``FloatLib.Floats.Formats.Flocq.magnitude, 2 =>
      let range := (← real arguments[1]!).abs
      if range.isPoint && range.lower == 0 then return 0
      let base ← integer (← mkAppM ``Int.ofNat #[← mkAppM ``Radix.base #[arguments[0]!]])
      let lower := magnitude base.toNat range.lower
      unless 0 < range.lower && lower == magnitude base.toNat range.upper do
        throwError "roundoff_check: the enclosure of `{arguments[1]!}` does not determine its \
          exponent"
      return lower
  | some ``FloatLib.Floats.Formats.Flocq.cexp, 4 =>
      let exponent ← integer
        (mkApp2 (mkConst ``FloatLib.Floats.Formats.Flocq.magnitude) arguments[0]! arguments[3]!)
      integer (mkApp arguments[1]! (toExpr exponent))
  | _, _ =>
      let some (value, _) ← run (← mkAppM ``some #[← mkAppM ``Prod.mk #[term, q((1 : Nat))]]) |
        throwError "roundoff_check: no value for `{term}` at these inputs"
      return value

/-- Whether the proposition `premise` holds at the inputs: `some` when the evaluation settles it.
A comparison or an equality of real values is settled by their enclosures, when these are
separated or are one point. A conjunction, a disjunction, a negation and an implication are
settled through their parts, and a decidable proposition about data by running its decision. A
condition on every step of a loop is not settled. -/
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
  if (premise.find? fun term => term.isConstOf ``Real).isSome then return none
  let some decidable ← synthInstance? (← mkAppM ``Decidable #[premise]) | return none
  try return some (← decide premise decidable) catch _ => return none

/-- An enclosure of the closed real term `term`: field operations by rational interval
arithmetic whose ends are trimmed outward to dyadic numbers, square roots, exponentials and
logarithms by enclosures, a decoded floating-point value by running the program that computes it,
the spacing of a floating-point grid from the exponent of its argument, a branch by its
condition, a loop step by step, and any other term through its definition. -/
partial def real (term : Lean.Expr) : EvalM Range := do
  let term ← instantiateMVars term
  if let some known ← named? term then return known
  let term := term.consumeMData.headBeta
  if let .letE _ _ value body _ := term then return ← real (body.instantiate1 value)
  let arguments := term.getAppArgs
  let fail {α : Type} : EvalM α :=
    throwError "roundoff_check: no value for `{term}` at these inputs"
  match term.getAppFn.constName?, arguments.size with
  | some ``HAdd.hAdd, 6 => return (← real arguments[4]!).add (← real arguments[5]!)
  | some ``HSub.hSub, 6 => return (← real arguments[4]!).sub (← real arguments[5]!)
  | some ``HMul.hMul, 6 => return (← real arguments[4]!).mul (← real arguments[5]!)
  | some ``HDiv.hDiv, 6 =>
      let divisor ← real arguments[5]!
      -- Lean's division by zero is zero.
      if divisor.isPoint && divisor.lower == 0 then return .point 0
      let some inverse := divisor.inv? |
        throwError "roundoff_check: the divisor `{arguments[5]!}` is not separated from zero"
      return (← real arguments[4]!).mul inverse
  | some ``Neg.neg, 3 => return (← real arguments[2]!).neg
  | some ``Inv.inv, 3 =>
      let value ← real arguments[2]!
      if value.isPoint && value.lower == 0 then return .point 0
      let some inverse := value.inv? |
        throwError "roundoff_check: `{arguments[2]!}` is not separated from zero"
      return inverse
  | some ``abs, 4 => return (← real arguments[3]!).abs
  | some ``Max.max, 4 => return (← real arguments[2]!).max (← real arguments[3]!)
  | some ``Min.min, 4 => return (← real arguments[2]!).min (← real arguments[3]!)
  | some ``Real.sqrt, 1 => return (← real arguments[0]!).sqrt
  | some ``Real.exp, 1 => return (← real arguments[0]!).exp
  | some ``Real.log, 1 =>
      let some result := (← real arguments[0]!).log? |
        throwError "roundoff_check: the argument `{arguments[0]!}` of a logarithm is not above zero"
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
      if exponent ≥ 0 then return base.pow exponent.toNat
      let some inverse := (base.pow (-exponent).toNat).inv? | fail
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
      decoded term (← mkAppM ``some #[← mkAppOptM ``Int.cast #[q(ℚ), none, arguments[2]!]])
  | some ``Rat.cast, 3 | some ``RatCast.ratCast, 3 =>
      decoded term (← mkAppM ``some #[arguments[2]!])
  | some ``ExecFloat.Binary.toReal, _ =>
      decoded term (← mkAppM ``ExecFloat.Binary.toRat? #[arguments.back!])
  | some ``Model.toReal, _ => decoded term (← mkAppM ``Model.toRat? #[arguments.back!])
  | some ``ite, 5 =>
      match ← branch arguments[1]! arguments[2]! with
      | some true => return ← real arguments[3]!
      | some false => return ← real arguments[4]!
      | none => return (← real arguments[3]!).hull (← real arguments[4]!)
  | some ``dite, 5 =>
      let first := mkApp arguments[3]! (assumed arguments[1]!)
      let second := mkApp arguments[4]! (assumed (mkNot arguments[1]!))
      match ← branch arguments[1]! arguments[2]! with
      | some true => return ← real first
      | some false => return ← real second
      | none => return (← real first).hull (← real second)
  | some ``FloatLib.Floats.Formats.Flocq.ulp, 4 =>
      -- The spacing of the grid at the argument, which Flocq defines through a real logarithm.
      let range := (← real arguments[3]!).abs
      let base := (← integer
        (← mkAppM ``Int.ofNat #[← mkAppM ``Radix.base #[arguments[0]!]])).toNat
      return ⟨← spacing integer base arguments[1]! range.lower,
        ← spacing integer base arguments[1]! range.upper⟩
  | some ``Finset.sum, 5 =>
      -- A sum over every index of `Fin n`, or over `Finset.range n`.
      let some indices ← indices? arguments[0]! arguments[3]! | fail
      let mut total := Range.point 0
      for index in indices do
        total := total.add (← real (mkApp arguments[4]! index))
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

/-- What a generated statement bounds at one input. -/
structure Outcome where
  /-- The computed value, or `none` when it is not finite. -/
  computed : Option ℚ
  /-- The reference. -/
  reference : Range
  /-- The bound: `relative * |reference| + absolute`, or the absolute error. -/
  bound : Range
  /-- The premises that hold, that do not hold, and that the evaluation does not settle. -/
  premises : Nat × Nat × Nat
  /-- A premise that does not hold. -/
  failed? : Option Lean.Expr := none

/-- The magnitude that the reference has at least. -/
def Outcome.magnitude (outcome : Outcome) : ℚ := outcome.reference.abs.lower

/-- The error of the computed value against the reference, at most. -/
def Outcome.error? (outcome : Outcome) : Option ℚ :=
  outcome.computed.map fun value =>
    ((Range.point value).sub outcome.reference).abs.upper

/-- Whether the bound is at least the magnitude of the reference: the statement does not fix the
sign of the result at this input. -/
def Outcome.cancels (outcome : Outcome) : Bool := outcome.bound.upper ≥ outcome.magnitude

/-- Evaluate the statement `statement` of a generated theorem at closed inputs: its premises, the
case of a `match` or branch that the inputs select, and the bound it concludes. -/
partial def outcome (statement : Lean.Expr) (assumptions : List Lean.Expr := [])
    (premises : Nat × Nat × Nat := (0, 0, 0)) (failed? : Option Lean.Expr := none) :
    EvalM Outcome := do
  let count (verdict : Option Bool) : Nat × Nat × Nat := match verdict with
    | some true => (premises.1 + 1, premises.2.1, premises.2.2)
    | some false => (premises.1, premises.2.1 + 1, premises.2.2)
    | none => (premises.1, premises.2.1, premises.2.2 + 1)
  if let first :: rest := assumptions then
    let verdict ← premise first
    let failed? := if verdict == some false then failed? <|> some first else failed?
    return ← outcome statement rest (count verdict) failed?
  let statement ← whnfCore (← zetaReduce (← instantiateMVars statement))
  if let .forallE _ domain body _ := statement then
    unless ← isProp domain do
      throwError "roundoff_check: the statement still takes an argument of type `{domain}`"
    let verdict ← premise domain
    let failed? := if verdict == some false then failed? <|> some domain else failed?
    return ← outcome (body.instantiate1 (assumed domain)) [] (count verdict) failed?
  if let some (left, right) := statement.and? then
    -- The finiteness of the output beside its bound, or the two cases of a branch.
    if isFiniteness left then return ← outcome right [] premises failed?
    for side in [left, right] do
      let side ← whnfCore side
      let applies ← match side with
        | .forallE _ domain _ _ => pure ((← premise domain) != some false)
        | _ => pure true
      if applies then return ← outcome side [] premises failed?
    throwError "roundoff_check: no case of `{statement}` applies at these inputs"
  let computedOf (actual : Lean.Expr) : EvalM (Option ℚ) := do
    let value := actual.getAppArgs.back?.getD actual
    if actual.isAppOf ``ExecFloat.Binary.toReal then
      rational actual (← mkAppM ``ExecFloat.Binary.toRat? #[value])
    else if actual.isAppOf ``Model.toReal then
      rational actual (← mkAppM ``Model.toRat? #[value])
    else
      let range ← real actual
      pure (if range.isPoint then some range.lower else none)
  if statement.isAppOfArity ``MixedError 4 then
    let reference ← real (statement.getArg! 1)
    let relative ← real (statement.getArg! 2)
    let absolute ← real (statement.getArg! 3)
    return { computed := ← computedOf (statement.getArg! 0), reference, premises, failed?
             bound := (relative.mul reference.abs).add absolute }
  if statement.isAppOfArity ``LE.le 4 && (statement.getArg! 2).isAppOf ``abs &&
      (statement.getArg! 2).appArg!.isAppOfArity ``HSub.hSub 6 then
    let difference := (statement.getArg! 2).appArg!
    return { computed := ← computedOf (difference.getArg! 4), premises, failed?
             reference := ← real (difference.getArg! 5), bound := ← real (statement.getArg! 3) }
  if statement.isAppOf ``Exists then
    throwError "roundoff_check: a backward-error statement bounds perturbations of the inputs, \
      not the result; check the mixed or the closed theorem of the computation"
  throwError "roundoff_check: `{statement}` states no bound"

/-! ## Inputs -/

/-- A sampled input as the report shows it: a decimal for a scalar, the entries for a function
on `Fin n`, a list or an array, the parts of a pair or an option, and the constructor or builder
of a record or a container at its displayed arguments. -/
partial def display (value : Lean.Expr) : MessageData :=
  let value := value.consumeMData
  if value.isAppOfArity ``Neg.neg 3 then m!"-{display value.appArg!}"
  else if value.isAppOfArity ``OfScientific.ofScientific 5 then
    match (value.getArg! 2).nat?, (value.getArg! 4).nat? with
    | some mantissa, some exponent => m!"{mantissa}e-{exponent}"
    | _, _ => m!"{value}"
  else if value.isAppOfArity ``List.cons 3 || value.isAppOfArity ``List.nil 1 then
    let rec items (list : Lean.Expr) : List MessageData :=
      if list.isAppOfArity ``List.cons 3 then
        display (list.getArg! 1) :: items (list.getArg! 2)
      else []
    m!"[{MessageData.joinSep (items value) ", "}]"
  else if value.isAppOfArity ``List.toArray 2 then display value.appArg!
  else if value.isAppOfArity ``Prod.mk 4 then
    m!"({display (value.getArg! 2)}, {display (value.getArg! 3)})"
  else if value.isAppOfArity ``Option.some 2 then m!"some {display value.appArg!}"
  else if value.isAppOfArity ``Fin.mk 3 then display (value.getArg! 1)
  else if value.isApp && !value.getAppFn.isConstOf ``OfNat.ofNat &&
      value.getAppArgs.any (fun argument => (Check.scalars argument).size > 0) then
    -- A record or a built container: its constructor at the displayed arguments that hold data.
    let parts := value.getAppArgs.filterMap fun argument =>
      if (Check.scalars argument).isEmpty then none else some (display argument)
    let head := match value.getAppFn.constName? with
      | some name => MessageData.ofConstName name
      | none => m!"{value.getAppFn}"
    m!"{head} {MessageData.joinSep parts.toList " "}"
  else match value with
    | .lam _ _ body _ =>
        if body.isAppOfArity ``List.getD 4 then display (body.getArg! 1) else m!"{value}"
    | _ => m!"{value}"

/-- What the command samples. -/
structure Sampling where
  /-- The size given to every natural-number argument, and the length of a sampled list. -/
  size : Nat := 4
  /-- The floating-point type that a statement about any format is checked at. -/
  carrier : Lean.Expr

/-- A sampled value of the floating-point type `type`: a seven-digit decimal of magnitude between
`1e-4` and `1e3`, of either sign, as the literal the type reads. -/
def sampleScalar (type : Lean.Expr) : StateT StdGen MetaM Lean.Expr := do
  let draw (low high : Nat) : StateT StdGen MetaM Nat := do
    let (value, next) := randNat (← get) low high
    set next
    pure value
  let mantissa ← draw 1000000 9999999
  let exponent ← draw 4 10
  let negative ← draw 0 1
  let literal ← mkAppOptM ``OfScientific.ofScientific
    #[some type, none, some (mkNatLit mantissa), some (toExpr true), some (mkNatLit exponent)]
  if negative == 0 then return literal
  mkAppM ``Neg.neg #[literal]

/-- The function `function` at sampled arguments, when its result type is `type`: a proof it
takes is a placeholder when `premises` allows one, an instance is synthesized, an argument that
`type` determines is read off it, and any other argument is sampled by `sample`. `none` when the
result type is another one, or when the function takes a proof that `premises` does not allow. -/
def applied? (function : Name) (type : Lean.Expr) (premises : Bool)
    (sample : Lean.Expr → StateT StdGen MetaM Lean.Expr) :
    StateT StdGen MetaM (Option Lean.Expr) := do
  let saved ← Meta.saveState
  let head ← mkConstWithFreshMVarLevels function
  -- The binders as written: a result type that is a function, as a container may be, stays whole.
  let (arguments, binders, result) ← forallMetaTelescope (← inferType head)
  unless !result.getAppFn.isMVar && (← isDefEq result type) do
    saved.restore
    return none
  for argument in arguments, binder in binders do
    if ← argument.mvarId!.isAssigned then continue
    let domain ← instantiateMVars (← inferType argument)
    if ← isProp domain then
      unless premises do
        saved.restore
        return none
      argument.mvarId!.assign (assumed domain)
    else if binder.isInstImplicit then
      argument.mvarId!.assign (← synthInstance domain)
    else if (← whnfR domain).isSort then
      throwError "roundoff_check: the argument `{domain}` of `{.ofConstName function}` is not \
        determined by `{type}`"
    else
      argument.mvarId!.assign (← sample domain)
  return some (← instantiateMVars (mkAppN head arguments))

/-- A sampled value of `type`. A natural number is the size, a Boolean is drawn, an integer lies
within the size of zero, and an index of `Fin n` below a numeral `n`. A pair, an option, a
function on `Fin n`, a list and an array have sampled parts. An input that a registered builder
returns (`Extension.samples`) is the builder at sampled arguments, a type with decimal literals
is sampled as a scalar, and a record of data is its constructor at sampled fields. -/
partial def sample (sampling : Sampling) (type : Lean.Expr) : StateT StdGen MetaM Lean.Expr := do
  let type ← whnfR (← instantiateMVars type)
  let draw (low high : Nat) : StateT StdGen MetaM Nat := do
    let (value, next) := randNat (← get) low high
    set next
    pure value
  if type.isConstOf ``Nat then return mkNatLit sampling.size
  if type.isConstOf ``Bool then return toExpr ((← draw 0 1) == 1)
  if type.isConstOf ``Int then
    return toExpr ((← draw 0 (2 * sampling.size) : Nat) - sampling.size : Int)
  if type.isAppOfArity ``Fin 1 then
    let some bound := (← whnfD type.appArg!).nat? <|> (← whnfD type.appArg!).rawNatLit? |
      throwError "roundoff_check: the size `{type.appArg!}` is not a numeral"
    if bound == 0 then throwError "roundoff_check: `{type}` has no value to sample"
    let index := mkNatLit (← draw 0 (bound - 1))
    return ← mkAppM ``Fin.mk #[index, assumed (← mkAppM ``LT.lt #[index, type.appArg!])]
  if type.isAppOfArity ``Prod 2 then
    return ← mkAppM ``Prod.mk
      #[← sample sampling (type.getArg! 0), ← sample sampling (type.getArg! 1)]
  if type.isAppOfArity ``Option 1 then return ← mkAppM ``some #[← sample sampling type.appArg!]
  let entries (entry : Lean.Expr) (count : Nat) : StateT StdGen MetaM Lean.Expr := do
    let values ← (List.range count).mapM fun _ => sample sampling entry
    mkListLit entry values
  if let .forallE _ domain codomain _ := type then
    let domain ← whnfR domain
    if domain.isAppOfArity ``Fin 1 && !codomain.hasLooseBVars then
      let some count := (← whnfD domain.appArg!).nat? <|> (← whnfD domain.appArg!).rawNatLit? |
        throwError "roundoff_check: the size `{domain.appArg!}` is not a numeral"
      if count == 0 then
        return ← withLocalDeclD `i domain fun index => do
          mkLambdaFVars #[index] (← mkAppOptM ``Fin.elim0 #[some codomain, some index])
      let list ← entries codomain count
      let fallback ← sample sampling codomain
      return ← withLocalDeclD `i domain fun index => do
        mkLambdaFVars #[index] (← mkAppM ``List.getD #[list, ← mkAppM ``Fin.val #[index], fallback])
  if type.isAppOfArity ``List 1 then return ← entries type.appArg! sampling.size
  if type.isAppOfArity ``Array 1 then
    return ← mkAppM ``List.toArray #[← entries type.appArg! sampling.size]
  -- A registered builder of the type, such as a tensor from its entries.
  for builder in (← extension).samples do
    if let some value ← applied? builder type true (sample sampling) then return value
  if (← synthInstance? (← mkAppM ``OfScientific #[type])).isSome then return ← sampleScalar type
  -- A record that holds data only. A record with a proof field needs a builder that proves it.
  if let some head := type.getAppFn.constName? then
    if isStructure (← getEnv) head then
      let constructor := (getStructureCtor (← getEnv) head).name
      if let some value ← applied? constructor type false (sample sampling) then return value
  -- The type by its head: the carrier inside it is a long descriptor.
  let shown := match type.getAppFn.constName? with
    | some head => if type.getAppNumArgs == 0 then m!"{.ofConstName head}"
        else m!"{.ofConstName head} …"
    | none => m!"{type}"
  throwError "roundoff_check: no sampled input of type `{shown}`. The command samples a type \
    with decimal literals, a natural number, an integer, a Boolean, an index of `Fin n`, and \
    pairs, options, lists, arrays, functions on `Fin n` and records of these. Give the argument \
    to the theorem, or register a function that builds the type from such arguments \
    (`Extension.samples`)."

/-- The statement of a theorem of type `type` at arguments for its remaining binders: a sampled
value for data, a placeholder for a premise, an instance by synthesis, and for a type, a format or
another parameter the value that makes the floating-point types of the data `sampling.carrier`.
Returns the conclusion at those inputs, the premises in order and the sampled values by name. -/
def instantiate (sampling : Sampling) (type : Lean.Expr) :
    StateT StdGen MetaM (Lean.Expr × Array Lean.Expr × Array (Name × Lean.Expr)) := do
  let mut type ← whnfCore (← instantiateMVars type)
  let mut sampled := #[]
  let mut premises := #[]
  let mut parameters := #[]
  let mut instances := #[]
  while true do
    let .forallE name domain body info := type | break
    let domain ← instantiateMVars domain
    let kind ← whnfR domain
    let argument ← if ← isProp domain then do
        premises := premises.push domain
        pure (assumed domain)
      else if info.isInstImplicit then do
        let inferred ← mkFreshExprMVar domain .synthetic
        instances := instances.push inferred
        pure inferred
      else if kind.isSort || kind.isConstOf ``FloatFormat ||
          (kind.getAppFn.constName?.any fun head =>
            (`FloatLib.Floats.Formats.BinaryInterchange.Configured).isPrefixOf head) then do
        let parameter ← mkFreshExprMVar domain
        parameters := parameters.push (name, parameter)
        pure parameter
      else do
        -- The floating-point types that the datum mentions are the carrier.
        let open? := domain.find? fun term =>
          term.isAppOf ``FloatLib.Floats.ExecFloat && term.hasExprMVar
        if let some carrier := open? then
          unless ← isDefEq carrier sampling.carrier do
            throwError "roundoff_check: `{carrier}` is not the carrier `{sampling.carrier}`"
        let value ← sample sampling (← instantiateMVars domain)
        sampled := sampled.push (name, value)
        pure value
    type ← whnfCore (← instantiateMVars (body.instantiate1 argument))
  for inferred in instances do
    let goal := inferred.mvarId!
    unless ← goal.isAssigned do
      goal.assign (← synthInstance (← instantiateMVars (← goal.getType)))
  for (name, parameter) in parameters do
    if (← instantiateMVars parameter).hasExprMVar then
      throwError "roundoff_check: the argument `{name}` is not determined; apply the theorem to it"
  return (← instantiateMVars type, ← premises.mapM instantiateMVars, sampled)

end Check

/-- `#roundoff_check theorem` evaluates the bound of a generated theorem at inputs and reports
whether it is useful there.

The theorem is a term: a generated theorem, or one applied to some of its arguments, as in
`#roundoff_check dot_mixed x₀ y₀`. Arguments that are not given are sampled, twenty times unless
`(samples := k)` says otherwise, from `(seed := s)`; a sampled input that misses a premise the
command can evaluate is left out. A floating-point argument is a seven-digit
decimal between `1e-4` and `1e3` in magnitude, of either sign, a natural number is `(size := n)`,
four by default, a Boolean is drawn, and a pair, an option, a function on `Fin n`, a list, an
array or a record of data has sampled parts. A container of another library is sampled through
the builders that library registers (`Extension.samples`). A statement about every format is
checked in `(carrier := T)`, binary32 by default.

At each input the command runs the program, evaluates the reference and the budgets of the
statement, and reports the error, the bound and the bound over the magnitude of the reference. It
warns when the bound is at least that magnitude: there the theorem does not fix the sign of the
result, which is what cancellation does to a bound. Premises are assumed, and the report says
which of them hold at the input.

The values are exact rationals as long as the statement uses field operations, and enclosures for
square roots, exponentials and logarithms. The command reports. It proves nothing, and nothing
depends on it. -/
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
    let mut cancelling := 0
    let mut uncheckedPremises := false
    let mut evaluated := 0
    let mut worst? : Option (ℚ × Check.Outcome × Array (Name × Lean.Expr)) := none
    let mut errors := #[]
    let mut missed := 0
    let mut excluded? : Option (Check.Outcome × Array (Name × Lean.Expr)) := none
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
          for (_, value) in inputs do sampled := Check.scalars (← instantiateMVars value) sampled
          let outcome ← withCurrHeartbeats
            ((Check.outcome statement premises.toList).run' { sampled, programs? })
          -- A sampled input that misses a premise is not an input of the theorem.
          if outcome.failed?.isSome && !inputs.isEmpty then
            missed := missed + 1
            if excluded?.isNone then excluded? := some (outcome, inputs)
            restore saved
            continue
          evaluated := evaluated + 1
          uncheckedPremises := uncheckedPremises || outcome.premises.2.2 != 0
          if outcome.cancels then cancelling := cancelling + 1
          -- The input with the largest bound over magnitude is reported.
          let weight := if outcome.magnitude == 0 then outcome.bound.upper + 10 ^ 30
            else outcome.bound.upper / outcome.magnitude
          if worst?.all (·.1 < weight) then
            worst? := some (weight, outcome, ← inputs.mapM fun (name, value) =>
              return (name, ← instantiateMVars value))
        catch error =>
          errors := errors.push (← error.toMessageData.toString)
        restore saved
    finally
      setEnv initial
    let some (_, outcome, inputs) := worst? | do
      if let some (outcome, _) := excluded? then
        throwError "roundoff_check: none of the {missed} sampled inputs meets the premises of \
          the theorem, such as{indentExpr (outcome.failed?.getD default)}\ngive inputs that do"
      throwError "roundoff_check: no input could be evaluated: {errors[0]?.getD ""}"
    let mut report := m!"evaluated at {evaluated} input{if evaluated == 1 then "" else "s"}"
    unless missed == 0 do
      report := report ++ m!" ({missed} more sampled inputs miss a premise)"
    unless errors.isEmpty do
      report := report ++ m!" ({errors.size} more failed: {errors[0]!})"
    unless inputs.isEmpty do
      report := report ++ m!"; the largest bound over magnitude is at"
      for (name, value) in inputs do
        report := report ++ m!"\n  {name} := {Check.display value}"
    let computed := match outcome.computed with
      | some value => Check.format value 8
      | none => "not finite"
    let exactness := if outcome.reference.isPoint then "exact" else "enclosed"
    report := report ++ m!"\n  computed value  {computed}\
      \n  reference       {Check.format outcome.reference.lower 8} ({exactness})"
    match outcome.error? with
    | some error =>
        report := report ++ m!"\n  error           {Check.format error}"
        if error != 0 then
          report := report ++ m!"\n  bound           {Check.format outcome.bound.upper} \
            (bound / error = {Check.format (outcome.bound.upper / error) 3})"
        else report := report ++ m!"\n  bound           {Check.format outcome.bound.upper}"
    | none => report := report ++ m!"\n  bound           {Check.format outcome.bound.upper}"
    let (hold, fail, unsettled) := outcome.premises
    report := report ++
      m!"\n  premises        {hold} hold, {fail} do not, {unsettled} not evaluated"
    if let some failed := outcome.failed? then
      report := report ++ m!"\n  this premise does not hold, so the theorem says nothing \
        here:{indentExpr failed}"
    let note := "This is a report at the inputs above, not a proof."
    if outcome.failed?.isSome then
      logWarning m!"{report}\n  {note}"
    else if outcome.cancels then
      let magnitude := Check.format outcome.magnitude
      let extent := if count == 1 then "" else s!" at {cancelling} of {evaluated} inputs"
      logWarning m!"{report}\n  The bound is at least the magnitude {magnitude} of the \
        reference{extent}: there the theorem does not fix the sign of the result. The \
        computation cancels, or the bound is not relative to its result.\n  {note}"
    else
      let ratio := Check.format (outcome.bound.upper / outcome.magnitude) 3
      let extent := if uncheckedPremises then " where the premises hold"
        else if count == 1 then "" else " at every input"
      logInfo m!"{report}\n  bound / |reference| = {ratio}: the bound fixes the sign of the \
        result{extent}.\n  {note}"

end FloatLib.Floats.Formats.BinaryInterchange.Roundoff
