/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLib.Numerics.Enclosure.Expression.Backends
public meta import FloatLib.Numerics.Enclosure.Expression.Check
public meta import FloatLib.Numerics.Enclosure.Expression.Diagnose
public meta import Lean.Meta.LitValues
public meta import Mathlib.Util.Qq
public import FloatLib.Numerics.Enclosure.Expression.Backends -- shake: keep (public reexport)
public import FloatLib.Numerics.Enclosure.Expression.Check
public import FloatLib.Numerics.Enclosure.Expression.Diagnose -- shake: keep (public reexport)
public import Qq

/-!
# Failure diagnostics for interval proofs

When a binary-grid check fails, `Tactic.diagnoseFailure` explains why without constructing proof
evidence. Algebraic failures follow the checker's subdivision order, and `Expr.diagnose` locates
the first rejected operation on the failing box. A backend with registered functions is inspected
by reducing `Expr.diagnose` on the actual quoted backend. An enclosure that includes a forbidden
value is reported as an enclosure obstruction, and the message makes no claim about the real
subexpression.

A diagnostic retry doubles the endpoint precision. It describes only the inspected box, and the
tactic verifies every successful proof with its usual kernel check regardless. All the work stays on
the failure path, and the entry point restores the caller's metavariable state.

Diagnostics explain what the enclosures show. Only the caller that caught a failure knows whether a
heartbeat or recursion limit caused it, so no message here advises raising a budget.

Quoted-syntax readers unfold definitions, so they use `partial` with Lean's resource checks. The
obstruction itself comes from `Expr.diagnose`, which recurses structurally over the expression.
-/

public meta section

open Lean Meta Qq

namespace FloatLib.Numerics.Interval.Tactic

/--
A registered call as the diagnostics name it: the real function it encloses and, when its
registration states one, the argument enclosures that its enclosure accepts.
-/
structure RegisteredCall where
  /-- The real function or constant, such as `Real.log`. -/
  function : Name
  /-- The accepted argument enclosures, as a plural noun phrase, or `none` if not stated. -/
  acceptedDomain? : Option String := none

namespace Diagnostics

/-- Recover a closed natural literal after reducing its quoted expression. -/
def readNat (e : Q(Nat)) : MetaM Nat := do
  let some n := (← withTransparency .all (whnf e)).rawNatLit?
    | throwError "expected a closed natural number"
  return n

/-- Read a signed integer from Lean’s two literal constructors. -/
def readInt (e : Q(Int)) : MetaM Int := do
  let e : Q(Int) ← withTransparency .all (whnf e)
  match e with
  | ~q(Int.ofNat $n) => return Int.ofNat (← readNat n)
  | ~q(Int.negSucc $n) => return Int.negSucc (← readNat n)
  | _ => throwError "expected a closed integer"

/-- Decode a quoted rational exactly, retaining its signed numerator. -/
def readRat (e : Q(ℚ)) : MetaM ℚ := do
  if let some r ← getRatValue? e then return r
  return Rat.divInt (← readInt q(Rat.num $e)) (← readNat q(Rat.den $e))

mutual
/--
Read a closed quoted expression. Algebraic syntax is always read. A registered call is read, as
its index and arguments, only with `calls`, and then only a backend that carries the registered
enclosures evaluates the result; without `calls` a call is an error, which is what the diagnostics
of single inequalities rely on to name a call by its role.
-/
partial def readExpr (e : Q(Interval.Expr)) (calls : Bool := false) : MetaM Interval.Expr :=
  withIncRecDepth do
    checkSystem "interval diagnostics"
    let e : Q(Interval.Expr) ← whnf e
    match e with
    | ~q(Interval.Expr.const $r) => return .const (← readRat r)
    | ~q(Interval.Expr.var $i) => return .var (← readNat i)
    | ~q(Interval.Expr.unary $op $a) =>
      let op : Q(UnaryOp) ← whnf op
      let operation ← match op with
        | ~q(UnaryOp.neg) => pure UnaryOp.neg
        | ~q(UnaryOp.abs) => pure UnaryOp.abs
        | ~q(UnaryOp.inv) => pure UnaryOp.inv
        | ~q(UnaryOp.pow $n) => pure (UnaryOp.pow (← readNat n))
        | _ => throwError "expected an algebraic unary operation"
      return .unary operation (← readExpr a calls)
    | ~q(Interval.Expr.binary $op $a $b) =>
      let op : Q(BinaryOp) ← whnf op
      let operation ← match op with
        | ~q(BinaryOp.add) => pure BinaryOp.add
        | ~q(BinaryOp.sub) => pure BinaryOp.sub
        | ~q(BinaryOp.mul) => pure BinaryOp.mul
        | ~q(BinaryOp.div) => pure BinaryOp.div
        | ~q(BinaryOp.min) => pure BinaryOp.min
        | ~q(BinaryOp.max) => pure BinaryOp.max
        | _ => throwError "expected a closed binary operation"
      return .binary operation (← readExpr a calls) (← readExpr b calls)
    | ~q(Interval.Expr.ternary TernaryOp.fma $a $b $c) =>
      return .ternary .fma (← readExpr a calls) (← readExpr b calls) (← readExpr c calls)
    | ~q(Interval.Expr.call $index $args) =>
      unless calls do throwError "native interval diagnostics require algebraic syntax"
      return .call (← readNat index) (← readExprs args)
    | _ => throwError "native interval diagnostics require algebraic syntax"

/-- Read the arguments of a registered call, with the calls among them. -/
partial def readExprs (args : Q(List Interval.Expr)) : MetaM (List Interval.Expr) :=
  withIncRecDepth do
    let args : Q(List Interval.Expr) ← whnf args
    match args with
    | ~q([]) => return []
    | ~q($head :: $tail) => return (← readExpr head true) :: (← readExprs tail)
    | _ => throwError "expected a closed argument list"
end

/-- Decode the original rational coordinates in their variable-index order. -/
partial def readBox (box : Q(Box)) : MetaM Box :=
  withIncRecDepth do
    checkSystem "interval diagnostics"
    let box : Q(Box) ← whnf box
    match box with
    | ~q([]) => return []
    | ~q($head :: $tail) =>
      return ⟨← readRat q(Interval.lo $head), ← readRat q(Interval.hi $head)⟩ ::
        (← readBox tail)
    | _ => throwError "expected a closed rational box"

/-- Display an algebraic binary operation in a failed expression. -/
private def binaryName : BinaryOp → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
  | .min => "min"
  | .max => "max"

/-- Use the source real term when available, otherwise display its variable index. -/
def atomMessage (atoms : Array Lean.Expr) (i : Nat) : MessageData :=
  match atoms[i]? with
  | some atom => m!"{atom}"
  | none => m!"x[{i}]"

/-- Bound the displayed syntax so expanded sums do not bury the failed numerical bound. -/
def exprMessage (atoms : Array Lean.Expr) (e : Interval.Expr) : MessageData :=
  (go e).run' 32
where
  /-- Limit the displayed expression to the remaining node count. -/
  go (e : Interval.Expr) : StateM Nat MessageData := do
    let remaining ← get
    if remaining == 0 then return "…"
    set (remaining - 1)
    match e with
    | .const r => return if r < 0 ∨ r.den ≠ 1 then m!"({r})" else m!"{r}"
    | .var i => return atomMessage atoms i
    | .unary (.pow n) a => return m!"({← go a} ^ {n})"
    | .unary .neg a => return m!"(-{← go a})"
    | .unary .abs a => return m!"abs({← go a})"
    | .unary .inv a => return m!"inverse({← go a})"
    | .unary _ a => return m!"operation({← go a})"
    | .binary op a b => return m!"({← go a} {binaryName op} {← go b})"
    | .ternary .fma a b c => return m!"({← go a} * {← go b} + {← go c})"
    | .call index _ => return m!"registered operation {index}"

/-- Display both exact rational endpoints of an enclosure. -/
def rangeMessage (I : Interval ℚ) : MessageData :=
  m!"[{I.lo}, {I.hi}]"

/-- Show at most six coordinates so large aggregate goals retain readable diagnostics. -/
def boxMessage (atoms : Array Lean.Expr) (box : Box) : MessageData :=
  if box.isEmpty then "closed expression"
  else
    let entries := box.take 6 |>.zipIdx |>.map fun (I, i) =>
      m!"{atomMessage atoms i} in {rangeMessage I}"
    let rest := if box.length ≤ 6 then [] else [m!"… ({box.length - 6} more coordinates)"]
    MessageData.joinSep (entries ++ rest) ", "

/-- Interpret integer endpoints on the configured binary grid. -/
private def decodeRange (config : Backend.Config) (I : Interval Int) : Interval ℚ :=
  I.map (BinaryGrid.toRat config.precision)

/-- Check interruption and heartbeat limits before and after an advisory diagnosis. -/
private def checkedDiagnose (e : Interval.Expr) (B : Backend Int)
    (env : Nat → Option (Interval Int)) : MetaM (Diagnosis (Interval Int)) := do
  checkSystem "interval diagnostics"
  let result := e.diagnose B env
  checkSystem "interval diagnostics"
  return result

/-- Whether a decoded enclosure includes zero. -/
private def includesZero (I : Interval ℚ) : Bool :=
  decide (I.lo ≤ 0) && decide (0 ≤ I.hi)

/-- The message for a rejected operation that the enclosures of its operands do not explain. -/
private def unknownMessage (atoms : Array Lean.Expr) (node : Interval.Expr) : MessageData :=
  m!"the backend returned no enclosure for {exprMessage atoms node}; reason unknown."

/-- Explain the rejection of the operation at `node` from the decoded enclosures of its operands.
A division or reciprocal whose denominator enclosure includes zero says so. -/
private def rejectedMessage (atoms : Array Lean.Expr) (node : Interval.Expr)
    (inputs : List (Interval ℚ)) : MessageData :=
  match node, inputs with
  | .const r, _ => m!"the backend could not enclose the constant {r}"
  | .unary .inv a, [I] =>
    if includesZero I then
      m!"inverse: {exprMessage atoms a} is enclosed by {rangeMessage I}, which includes zero; \
        the denominator enclosure must exclude zero."
    else unknownMessage atoms node
  | .binary .div _ b, [_, J] =>
    if includesZero J then
      m!"division in {exprMessage atoms node}: denominator {exprMessage atoms b} is enclosed \
        by {rangeMessage J}, which includes zero; the denominator enclosure must exclude zero."
    else unknownMessage atoms node
  | .call index _, _ =>
    m!"registered operation {index} returned no enclosure; check its domain conditions or \
      increase the approximation settings."
  | _, _ => unknownMessage atoms node

/-- The node that an obstruction of `Expr.diagnose` names, with the message that explains it. -/
private def obstructionMessage (atoms : Array Lean.Expr) :
    Obstruction → Interval.Expr × MessageData
  | .missingVariable i => ⟨.var i, m!"no interval is available for {atomMessage atoms i}"⟩
  | .rejected node inputs => ⟨node, rejectedMessage atoms node inputs⟩
  | .undecodable node => ⟨node, unknownMessage atoms node⟩

/-- A diagnostic search either certifies its boxes, isolates a failing leaf, or runs out of fuel. -/
private inductive SearchResult where
  | certified
  | leaf (box : Box) (splits : Nat)
  | limited

/--
Mirror `Expr.checkZero`'s short-circuit order with a bounded number of diagnostic box visits.
The numerical decisions and the choice of split remain those of `checkBoxZero` and `bisect?`.
-/
private def findLeaf (e : Interval.Expr) (B : Backend Int) (relation : Relation)
    (box : Box) (depth splits : Nat) : StateRefT Nat MetaM SearchResult :=
  withIncRecDepth do
    checkSystem "interval diagnostics"
    let fuel ← get
    if fuel == 0 then return .limited
    set (fuel - 1)
    let passed := e.checkBoxZero B relation box
    checkSystem "interval diagnostics"
    if passed then return .certified
    match depth with
    | 0 => return .leaf box splits
    | depth + 1 =>
      let some (left, right) := box.bisect? | return .leaf box splits
      match ← findLeaf e B relation left depth (splits + 1) with
      | .certified => findLeaf e B relation right depth (splits + 1)
      | result => return result
termination_by depth

/--
Probe one larger precision without treating a diagnostic retry as a proof.

`readExpr` accepts only algebraic expressions, and the binary-grid backend reads the Taylor degree
only for elementary functions, so a larger degree could not change a diagnosed check.
-/
private def retryMessage (e : Interval.Expr) (obstruction : Option Interval.Expr)
    (box : Box) (relation : Relation) (config : Backend.Config) :
    MetaM (Option MessageData) := do
  -- One bounded probe doubles the precision; a successful leaf is not a proof of the box from
  -- which it was subdivided.
  let candidates :=
    if config.precision < 128 then
      [("precision", max 16 (2 * config.precision),
        { config with precision := max 16 (2 * config.precision) })] else []
  for (setting, value, trial) in candidates do
    checkSystem "interval diagnostics"
    let B := Backend.binaryGrid trial
    let passed := e.checkBoxZero B relation box
    checkSystem "interval diagnostics"
    if passed then
      return some m!"A diagnostic retry passes on this box with {setting} := {value}; \
        retry the tactic with that setting."
    if let some operation := obstruction then
      if let some intervals := box.enclose? B then
        if (← checkedDiagnose operation B (fun i => intervals[i]?)).value?.isSome then
          return some m!"A diagnostic retry encloses this operation with {setting} := {value}; \
            the full inequality still needs checking."
  return none

/-- Explain a failed leaf and distinguish subdivision exhaustion from an unsplittable box. -/
private def leafMessage (atoms : Array Lean.Expr) (e : Interval.Expr) (box : Box)
    (relation : Relation) (config : Backend.Config) (depth splits : Nat) : MetaM MessageData := do
  let B := Backend.binaryGrid config
  let some intervals := box.enclose? B
    | return "interval could not certify: the backend could not enclose the input box."
  let (reason, obstruction) ← match ← checkedDiagnose e B (fun i => intervals[i]?) with
    | .success I =>
      let required := if relation == .negative then "< 0" else "≤ 0"
      pure (m!"the enclosure of {exprMessage atoms e} is {rangeMessage (decodeRange config I)}; \
        its upper endpoint does not establish {required}.", none)
    | .failure found =>
      let (node, message) := obstructionMessage atoms found
      pure (message, some node)
  let splittable := box.bisect?.isSome
  let budget := if !splittable then
      m!"No input interval can be subdivided."
    else m!"Subdivision depth {depth} exhausted after {splits} splits on this branch."
  let hint ← retryMessage e obstruction box relation config
  let hint := hint.orElse fun _ =>
    if splittable then some "Try tighter input bounds or more subdivision depth." else none
  let message := m!"interval could not certify: {reason}\n\
    Box: {boxMessage atoms box}. {budget}"
  return match hint with
    | some hint => m!"{message}\n{hint}"
    | none => message

/-- Diagnose a quoted expression on quoted binary-grid inputs by reducing `Expr.diagnose`. -/
private def diagnoseQuoted (backend : Q(Backend Int)) (inputs : Q(List (Interval Int)))
    (e : Q(Interval.Expr)) : MetaM Q(Diagnosis (Interval Int)) := do
  checkSystem "interval diagnostics"
  withTransparency .all (whnf q(Interval.Expr.diagnose $e $backend (fun i => $inputs[i]?)))

/-- Decode a quoted binary-grid enclosure to its exact rational endpoints. -/
private def readRange (precision : Nat) (I : Q(Interval Int)) : MetaM (Interval ℚ) :=
  return ⟨BinaryGrid.toRat precision (← readInt q(Interval.lo $I)),
    BinaryGrid.toRat precision (← readInt q(Interval.hi $I))⟩

/-- Read the elements of a closed quoted list of expressions. -/
partial def readArguments (args : Q(List Interval.Expr)) :
    MetaM (List Q(Interval.Expr)) := do
  let args : Q(List Interval.Expr) ← whnf args
  match args with
  | ~q([]) => return []
  | ~q($head :: $tail) => return head :: (← readArguments tail)
  | _ => throwError "expected a closed argument list"

/-- An operation that the backend rejected, with the enclosures of the operands it received. -/
private inductive Rejection where
  /-- A registered call, by call index, with its arguments and their enclosures. -/
  | call (index : Nat) (arguments : List (Q(Interval.Expr) × Interval ℚ))
  /-- A division or reciprocal whose denominator enclosure contains zero. -/
  | division (expression denominator : Q(Interval.Expr)) (range : Interval ℚ)
  /-- Another rejected operation, or an input the backend could not enclose. -/
  | other (expression : Q(Interval.Expr))

/-- Read a closed quoted list of rational intervals, such as the decoded operand enclosures of a
rejected operation. -/
private partial def readRanges (ranges : Q(List (Interval ℚ))) : MetaM (List (Interval ℚ)) := do
  let ranges : Q(List (Interval ℚ)) ← withTransparency .all (whnf ranges)
  match ranges with
  | ~q([]) => return []
  | ~q($I :: $rest) =>
    return ⟨← readRat q(Interval.lo $I), ← readRat q(Interval.hi $I)⟩ :: (← readRanges rest)
  | _ => throwError "expected a closed list of intervals"

/-- The first operation, in evaluation order, whose enclosure the backend rejects, read from a
reduced failure of `Expr.diagnose`. A variable without an interval is reported as itself. -/
private def readRejection (diagnosis : Q(Diagnosis (Interval Int))) : MetaM Rejection := do
  let ~q(Diagnosis.failure $obstruction) := diagnosis
    | throwError "expected a closed interval diagnosis"
  let obstruction : Q(Obstruction) ← withTransparency .all (whnf obstruction)
  match obstruction with
  | ~q(Obstruction.rejected $node $ranges) =>
    let node : Q(Interval.Expr) ← whnf node
    match node with
    | ~q(Interval.Expr.call $index $args) =>
      return .call (← readNat index) ((← readArguments args).zip (← readRanges ranges))
    | ~q(Interval.Expr.unary $op $a) =>
      let op : Q(UnaryOp) ← whnf op
      let ~q(UnaryOp.inv) := op | return .other node
      let [I] ← readRanges ranges | return .other node
      return if includesZero I then .division node a I else .other node
    | ~q(Interval.Expr.binary $op $_numerator $b) =>
      let op : Q(BinaryOp) ← whnf op
      let ~q(BinaryOp.div) := op | return .other node
      let [_, J] ← readRanges ranges | return .other node
      return if includesZero J then .division node b J else .other node
    | _ => return .other node
  | ~q(Obstruction.missingVariable $index) => return .other q(Interval.Expr.var $index)
  | ~q(Obstruction.undecodable $node) => return .other node
  | _ => throwError "expected a closed interval obstruction"

/-- A quoted operand as source syntax, or `none` when it is not algebraic, such as a call. -/
private def operandText? (atoms : Array Lean.Expr) (e : Q(Interval.Expr)) :
    MetaM (Option MessageData) := do
  try
    return some (exprMessage atoms (← readExpr e))
  catch error =>
    if error.isInterrupt || error.isRuntime then throw error
    return none

/-- Show a quoted operand as source syntax when it is algebraic, otherwise by its role. -/
private def operandMessage (atoms : Array Lean.Expr) (role : MessageData)
    (e : Q(Interval.Expr)) : MetaM MessageData :=
  return (← operandText? atoms e).getD role

/--
Name argument `k` of a call with `count` arguments, then its source syntax when that is algebraic,
and its enclosure: `its argument x in [0, 1]`, or `its second argument in [0, 1]` for an argument
that is itself a registered call.
-/
private def argumentMessage (atoms : Array Lean.Expr) (count k : Nat) (arg : Q(Interval.Expr))
    (range : Interval ℚ) : MetaM MessageData := do
  let role := if count == 1 then "its argument" else match k with
    | 0 => "its first argument"
    | 1 => "its second argument"
    | 2 => "its third argument"
    | _ => s!"its argument {k + 1}"
  return match ← operandText? atoms arg with
    | some text => m!"{role} {text} in {rangeMessage range}"
    | none => m!"{role} in {rangeMessage range}"

/-- Explain a rejected operation, quoting the accepted domain that its registration states. -/
private def rejectionMessage (atoms : Array Lean.Expr) (calls : Array RegisteredCall) :
    Rejection → MetaM MessageData
  | .call index arguments => do
    let call? := calls[index]?
    let function := match call? with
      | some call => m!"the {MessageData.ofConstName call.function} enclosure"
      | none => m!"registered operation {index}"
    let operands ← arguments.zipIdx.mapM fun ((arg, range), k) =>
      argumentMessage atoms arguments.length k arg range
    let rejected := match operands with
      | [] => m!"{function} returned no bounds"
      | _ => m!"{function} rejected {MessageData.joinSep operands " and "}"
    return match call?.bind (·.acceptedDomain?) with
      | some domain => m!"{rejected}. It accepts only {domain}."
      | none => m!"{rejected}."
  | .division expression denominator range => do
    let operation ← operandMessage atoms "a division" expression
    let denominator ← operandMessage atoms "its denominator" denominator
    return m!"in {operation}, {denominator} is enclosed by {rangeMessage range}, which \
      includes zero; the denominator enclosure must exclude zero."
  | .other expression => do
    let operation ← operandMessage atoms "an operation" expression
    return m!"the backend returned no enclosure for {operation}."

/-- Explain why the backend could not evaluate the expression on the original box, from the
reduced diagnosis of that evaluation. -/
private def rejectedOnBox (atoms : Array Lean.Expr) (calls : Array RegisteredCall)
    (diagnosis : Q(Diagnosis (Interval Int))) (boxText : MessageData) : MetaM MessageData := do
  let reason ← rejectionMessage atoms calls (← readRejection diagnosis)
  return m!"interval could not certify: on the original box, {reason}\nBox: {boxText}."

end Diagnostics

/--
Inspect the actual registered backend by reduction, within the caller's diagnostic budget.

The displayed enclosure belongs to the original box, and subdivision may have narrower children.
When the backend rejects an operation on that box, the message names it and, for a registered call,
quotes the accepted domain from `calls`, the registered calls in call-index order. The relation is
reduced as in `diagnoseFailure`, and a term that is neither relation is an error.
-/
def diagnoseRegisteredFailure (expression : Q(Interval.Expr)) (backend : Q(Backend Int))
    (box : Q(Box)) (config : Q(Backend.Config)) (relation : Q(Relation)) (depth : Q(Nat))
    (atoms : Array Lean.Expr := #[]) (calls : Array RegisteredCall := #[]) :
    MetaM MessageData := withoutModifyingState do
  let bounds ← Diagnostics.readBox box
  let boxText := Diagnostics.boxMessage atoms bounds
  let intervals : Q(Option (List (Interval Int))) ←
    withTransparency .all (whnf q(Box.enclose? $box $backend))
  let ~q(some $inputs) := intervals
    | return m!"interval could not enclose the original input box: {boxText}."
  let precision ← Diagnostics.readNat q(Backend.Config.precision $config)
  let diagnosis ← Diagnostics.diagnoseQuoted backend inputs expression
  let ~q(Diagnosis.success $I) := diagnosis
    | Diagnostics.rejectedOnBox atoms calls diagnosis boxText
  let range ← Diagnostics.readRange precision I
  let relation : Q(Relation) ← whnf relation
  let strict ← match relation with
    | ~q(Relation.negative) => pure true
    | ~q(Relation.nonpositive) => pure false
    | _ => throwError "expected a closed interval relation"
  let required := if strict then "< 0" else "≤ 0"
  if (if strict then range.hi < 0 else range.hi ≤ 0) then
    return m!"interval could not certify: the enclosure on the original box establishes \
      {required}, but kernel verification failed."
  let depth ← Diagnostics.readNat depth
  return m!"interval could not certify: on the original box, the expression is enclosed by \
    {Diagnostics.rangeMessage range}; its upper endpoint does not establish {required}.\n\
    Box: {boxText}. Verification used subdivision depth {depth}. Try tighter input bounds, \
    more subdivision, or higher approximation settings."

/--
Inspect the executable checker before kernel verification. A failed leaf can reject the attempt
early, but this advisory result never supplies evidence for a successful proof.
-/
def preflightCheck (expression : Q(Interval.Expr)) (box : Q(Box))
    (config : Q(Backend.Config)) (relation : Q(Relation)) (depth : Q(Nat)) :
    MetaM (Option Bool) := withoutModifyingState do
  let e ← Diagnostics.readExpr expression
  let box ← Diagnostics.readBox box
  let config : Backend.Config :=
    ⟨← Diagnostics.readNat q(Backend.Config.precision $config),
      ← Diagnostics.readNat q(Backend.Config.degree $config)⟩
  let relation : Q(Relation) ← whnf relation
  let relation ← match relation with
    | ~q(Relation.nonpositive) => pure Relation.nonpositive
    | ~q(Relation.negative) => pure Relation.negative
    | _ => throwError "expected a closed interval relation"
  let depth ← Diagnostics.readNat depth
  let (result, _) ←
    (Diagnostics.findLeaf e (Backend.binaryGrid config) relation box depth 0).run 512
  return match result with
    | .certified => some true
    | .leaf _ _ => some false
    | .limited => none

/--
Explain a failed `Expr.checkZero` from its quoted expression, box, binary-grid configuration,
relation, and subdivision depth. The optional `atoms` array supplies the original real terms in
variable index order, and without it variables are displayed as `x[i]`.

Call it only after kernel verification fails. It returns advisory text and never proof evidence,
restores Meta state even on exceptions, and propagates interrupts, heartbeat exhaustion, and
recursion limits. Unknown inspection failures get a generic diagnostic, and a bounded search can
report that its own diagnostic budget ran out without claiming that subdivision was exhausted.
-/
def diagnoseFailure (expression : Q(Interval.Expr)) (box : Q(Box))
    (config : Q(Backend.Config)) (relation : Q(Relation)) (depth : Q(Nat))
    (atoms : Array Lean.Expr := #[]) : MetaM MessageData := withoutModifyingState do
  try
    checkSystem "interval diagnostics"
    for input in [expression, box, config, relation, depth] do
      let input ← instantiateMVars input
      if input.hasFVar || input.hasMVar then
        throwError "diagnostics require closed checker inputs"
    let e ← Diagnostics.readExpr expression
    let box ← Diagnostics.readBox box
    let config : Backend.Config :=
      ⟨← Diagnostics.readNat q(Backend.Config.precision $config),
        ← Diagnostics.readNat q(Backend.Config.degree $config)⟩
    let relation : Q(Relation) ← whnf relation
    let relation ← match relation with
      | ~q(Relation.nonpositive) => pure Relation.nonpositive
      | ~q(Relation.negative) => pure Relation.negative
      | _ => throwError "expected a closed interval relation"
    let depth ← Diagnostics.readNat depth
    let (result, _) ←
      (Diagnostics.findLeaf e (Backend.binaryGrid config) relation box depth 0).run 512
    let message ← match result with
    | .certified =>
      return "interval could not certify: the executable checker accepts this goal, but kernel \
        verification failed."
    | .limited =>
      return m!"interval could not certify: the diagnostic budget of 512 boxes was exhausted \
        before a failing leaf was isolated (subdivision depth {depth})."
    | .leaf box splits => Diagnostics.leafMessage atoms e box relation config depth splits
    checkSystem "interval diagnostics"
    return message
  catch error =>
    if error.isInterrupt || error.isRuntime then throw error
    return "interval could not certify this inequality; diagnostics could not inspect the \
      checker inputs or backend failure."

end FloatLib.Numerics.Interval.Tactic
