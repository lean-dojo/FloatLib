/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLib.Tactic.Interval.Coeff
public meta import FloatLib.Tactic.Interval.Diagnostics -- shake: keep (public reexport)
public meta import FloatLib.Tactic.Interval.Reify
public meta import FloatLib.Tactic.KernelCheck -- shake: keep (public reexport)
public import FloatLib.Numerics.Coeff.Bound
public import FloatLib.Numerics.Enclosure.Expression.BackendsProof
public import FloatLib.Numerics.Enclosure.Expression.CheckProof
public import FloatLib.Tactic.Interval.Bounds
public meta import FloatLib.Tactic.Interval.Bounds
public import FloatLib.Tactic.Interval.Coeff
public import FloatLib.Tactic.Interval.Diagnostics
public import FloatLib.Tactic.Interval.Reify
public import FloatLib.Tactic.KernelCheck

/-!
# Interval proofs from rational bounds

`interval` proves real inequalities by evaluating certified interval expressions. It reads rational
bounds from the local context and first tries algebraic expressions with exact rational endpoints. A
binary-grid backend then handles the goals that remain, and it subdivides the widest input interval
when its first enclosure is inconclusive. Rational constants are read exactly, powers of numerals
up to the exponent `2 ^ 20` included, above Lean's default `exponentiation.threshold`
(`withExponentLimit`).

Finite sums, dot products, matrix products, and supported norms expand through Mathlib equalities,
and pointwise hypotheses supply the bounds of their entries. Real and nonnegative-real inequalities
use the same checker, with nonnegative-real inputs supplying their zero lower bound automatically.

Three options tune the search. `precision` sets the fractional endpoint bits, `degree` the
elementary-function approximation degree, and `depth` the subdivision depth. Lean's kernel verifies
a closed Boolean check, and the expression equality and the input bounds are proved as well. No
sampled values enter the proof. The closed check goes through `KernelCheck.prove`, so the rules
tagged `@[kernel_optimize]` rewrite it before the kernel decides it, as they do for
`float_decide`.

A bound over a whole domain, `∀ u : ℝ, …` for a trigonometric polynomial, `∀ x ∈ Set.Icc lo hi, …`
for a power or Chebyshev series, or `∀ z : ℂ, ‖z‖ = 1 → …` for a polynomial in `z`, goes to the
coefficient bounds of `FloatLib.Tactic.Interval.Coeff` first. The options `lower` and `upper`
take sum-of-squares certificates for sharp bounds. On a finite interval the tactic can fall back
to subdivision.
-/

public meta section

open Lean Elab Tactic Meta Qq

namespace FloatLib.Numerics.Interval.Tactic

/-- Bound kernel verification independently of the surrounding declaration's heartbeat setting. -/
def withCheckBudget {α : Type} (heartbeats : Nat) (action : TacticM α) : TacticM α := do
  if heartbeats == 0 then
    throwError "interval maxHeartbeats must be positive"
  FloatLib.Tactic.KernelCheck.withBudget heartbeats action

/--
Prove the closed check `proposition` with `KernelCheck.prove` within the budget, so that the
rules tagged `@[kernel_optimize]` apply to it, and store the proof as a fresh auxiliary lemma
once the kernel has checked all of it. When the kernel rejects the check, the error is the
kernel's own, which `resourceLimit?` reads.
-/
def verifyClosedCheck (proposition : Q(Prop)) (heartbeats : Nat) : TacticM Lean.Expr :=
  withCheckBudget heartbeats do
    let proof ← FloatLib.Tactic.KernelCheck.prove proposition
      (maxHeartbeats := some heartbeats) (tactic := `interval)
    let name ← mkAuxLemma [] proposition proof (cache := false)
    return mkConst name

/-- A resource limit that stopped a verification attempt. -/
inductive ResourceLimit where
  /-- The heartbeat budget, which `(maxHeartbeats := ...)` sets. -/
  | heartbeats
  /-- The recursion depth, which `set_option maxRecDepth` sets. -/
  | recursion

/--
The kernel limit that stopped a failed verification attempt, if one did.

The kernel reports its limits as ordinary errors whose text `Kernel.Exception.toMessageData` fixes,
so they are recognized by that text, and only these are classified. An elaboration limit is a
runtime exception, which `try ... catch` in `TacticM` rethrows before any handler runs, so it ends
the tactic with Lean's own heartbeat or recursion error instead. Any other failure, such as a
checker that returns `false`, isn't a resource failure, even when the executable preflight passed.
-/
def resourceLimit? (error : Exception) : MetaM (Option ResourceLimit) := do
  let text ← error.toMessageData.toString
  if text.startsWith "(kernel) deterministic timeout" then return some .heartbeats
  if text.startsWith "(kernel) deep recursion" then return some .recursion
  return none

/--
The advice that follows a failure message when `limit` stopped the kernel verification of
`attempt`, or nothing when no limit did.
-/
def resourceAdvice (attempt : String) (maxHeartbeats : Nat) :
    Option ResourceLimit → MessageData
  | some .heartbeats =>
      m!"\nKernel verification of {attempt} ran out of the interval budget of {maxHeartbeats} \
        heartbeats; a larger `(maxHeartbeats := ...)` may be needed."
  | some .recursion =>
      m!"\nKernel verification of {attempt} exceeded the maximum recursion depth; a larger \
        `set_option maxRecDepth` may be needed."
  | none => m!""

/-- Name the registered calls of an expression, in call-index order, for failure diagnostics. -/
def registeredCalls (registrations : Array Name) : MetaM (Array RegisteredCall) :=
  registrations.mapM fun registration => do
    let (_, function, _, _) ← extensionCertificate registration
    pure { function := function.constName!
           acceptedDomain? := Interval.acceptedDomain? registration }

/--
The tables of the registered calls of a reified expression, in call-index order: the executable
enclosures, the real functions they enclose, and the proof that connects them.
-/
structure ExtensionTables where
  /-- The enclosure of each registered call. -/
  extensions : Q(List Extension)
  /-- The real function of each registered call. -/
  functions : Q(List (List ℝ → ℝ))
  /-- Each enclosure contains its function on every accepted input. -/
  sound : Q(ExtensionsSound $extensions $functions)

/-- Assemble the tables of the registrations that a reified expression calls. -/
def extensionTables (registrations : Array Name) : MetaM ExtensionTables := do
  let mut extensions : Q(List Extension) := q([])
  let mut functionTable : Q(List (List ℝ → ℝ)) := q([])
  let mut extensionProof : Lean.Expr := q(extensionsSound_nil)
  for name in registrations.reverse do
    let (E, function, _, sound) ← extensionCertificate name
    let quotedFunction : Q(RealFunction (Extension.arity $E)) ← pure function
    let proof : Q(Extension.Sound $E $quotedFunction) ← pure sound
    let currentProof : Q(ExtensionsSound $extensions $functionTable) ← pure extensionProof
    let newExtensions : Q(List Extension) := q($E :: $extensions)
    let newFunctions : Q(List (List ℝ → ℝ)) :=
      q(RealFunction.apply $quotedFunction :: $functionTable)
    let newProof : Q(ExtensionsSound $newExtensions $newFunctions) :=
      q(ExtensionsSound.cons $currentProof $proof)
    extensions := newExtensions
    functionTable := newFunctions
    extensionProof := newProof
  return ⟨extensions, functionTable, extensionProof⟩

/--
The backend of a check on endpoints of type `α`: the registered enclosures added to a base
backend, the real functions of the registered calls, and the containment proof.
-/
structure CheckedBackend (α : Q(Type)) where
  /-- The real function of each registered call, by call index. -/
  functions : Q(Nat → List ℝ → ℝ)
  /-- The base backend with the registered enclosures. -/
  backend : Q(Backend $α)
  /-- Every successful operation of the backend encloses its real result. -/
  sound : Q(Backend.Sound $backend $functions)

/-- The binary-grid backend at `config` with the registered enclosures of `tables`. -/
def ExtensionTables.gridBackend (tables : ExtensionTables) (config : Q(Backend.Config)) :
    CheckedBackend q(Int) :=
  have extensions : Q(List Extension) := tables.extensions
  have functions : Q(List (List ℝ → ℝ)) := tables.functions
  have sound : Q(ExtensionsSound $extensions $functions) := tables.sound
  ⟨q(extensionValues $functions),
    q(Backend.withExtensions (Backend.binaryGrid $config) $config $extensions),
    q(Backend.withExtensions_sound (extensions := $extensions) (functions := $functions)
      (Backend.binaryGrid_sound $config) $config $sound)⟩

/-- The exact rational backend at `config` with the registered enclosures of `tables`. -/
def ExtensionTables.rationalBackend (tables : ExtensionTables) (config : Q(Backend.Config)) :
    CheckedBackend q(ℚ) :=
  have extensions : Q(List Extension) := tables.extensions
  have functions : Q(List (List ℝ → ℝ)) := tables.functions
  have sound : Q(ExtensionsSound $extensions $functions) := tables.sound
  ⟨q(extensionValues $functions),
    q(Backend.withExtensions (Backend.rational $config) $config $extensions),
    q(Backend.withExtensions_sound (extensions := $extensions) (functions := $functions)
      (Backend.rational_sound $config) $config $sound)⟩

/-- Verify a real or nonnegative-real inequality with exact rational or binary-grid bounds. -/
def close (precision degree depth : Nat)
    (maxHeartbeats : Nat := 20000) : TacticM Unit := withMainContext do
  let target : Q(Prop) ← instantiateMVars (← getMainTarget)
  let (lhs, rhs, strict) ← match target with
    | ~q(($a : ℝ) ≤ $b) => pure (a, b, false)
    | ~q(($a : ℝ) < $b) => pure (a, b, true)
    | ~q(($a : NNReal) ≤ $b) => pure (q(($a : ℝ)), q(($b : ℝ)), false)
    | ~q(($a : NNReal) < $b) => pure (q(($a : ℝ)), q(($b : ℝ)), true)
    | _ => throwError "interval expects a real or nonnegative-real inequality a ≤ b or a < b"
  let difference : Q(ℝ) := q($lhs - $rhs)
  let normalized ← normalizeAggregates difference
  let scalar : Q(ℝ) ← pure normalized.expr
  let (expression, cache) ← (reify scalar).run {}
  let atoms := cache.atoms
  let mut bounds := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if ← isProp decl.type then
      bounds := bounds ++ (← boundsOfProofFor atoms decl.toExpr)
  let data ← reifyBox bounds atoms.toList
  let box : Q(Box) ← pure data.box
  let reals : Q(List ℝ) ← pure data.reals
  let membership : Q(Box.ContainsReal $box (fun i => $reals[i]?.getD 0)) ←
    pure data.membership
  let values : Q(Nat → ℝ) ← pure q(fun i => $reals[i]?.getD 0)
  let precision : Q(Nat) ← pure (mkNatLit precision)
  let degree : Q(Nat) ← pure (mkNatLit degree)
  let depth : Q(Nat) ← pure (mkNatLit depth)
  let config : Q(Backend.Config) ← pure q(⟨$precision, $degree⟩)
  let tables ← extensionTables cache.extensions
  let ⟨functions, backend, backendProof⟩ := tables.gridBackend config
  let relation : Q(Relation) ← pure (if strict then q(.negative) else q(.nonpositive))
  let expanded : Q($difference = $scalar) ← normalized.getProof
  let interpreted : Q($scalar = Interval.Expr.eval $expression $values $functions) ←
    evalEquality scalar expression values cache functions
  let equality : Q($difference = Interval.Expr.eval $expression $values $functions) :=
    q(Eq.trans $expanded $interpreted)
  -- Without registered calls, every reified operation is algebraic. Exact rational endpoints
  -- retain equality at non-dyadic bounds, such as the upper bound 1/3. A kernel limit that stops
  -- this attempt is reported if the binary-grid attempt fails too.
  let mut exactLimit : Option ResourceLimit := none
  if cache.extensions.isEmpty then
    let ⟨_, exactBackend, exactBackendProof⟩ := tables.rationalBackend config
    let (exactProof?, limit) ← try
      let checked ← verifyClosedCheck
        q(Interval.Expr.checkZero $expression $exactBackend $relation $box 0 = true)
        maxHeartbeats
      pure (some checked, (none : Option ResourceLimit))
    catch error =>
      if error.isInterrupt then throw error
      pure (none, ← resourceLimit? error)
    exactLimit := limit
    if let some checked := exactProof? then
      let sound := mkAppN (mkConst ``Interval.Expr.checkZero_sound [Level.zero])
        #[functions, q(ℚ), expression, exactBackend, exactBackendProof,
          relation, box, q(0), checked, values, membership]
      let proof ← if strict then do
        let h : Q(Interval.Expr.eval $expression $values $functions < 0) := sound
        let h : Q($lhs - $rhs < 0) := q((Eq.symm $equality) ▸ $h)
        pure q(sub_neg.mp $h)
      else do
        let h : Q(Interval.Expr.eval $expression $values $functions ≤ 0) := sound
        let h : Q($lhs - $rhs ≤ 0) := q((Eq.symm $equality) ▸ $h)
        pure q(sub_nonpos.mp $h)
      closeMainGoal `interval proof
      return
  let checked : Q(Interval.Expr.checkZero $expression $backend $relation $box $depth = true) ←
    try
      let preflight ← if cache.extensions.isEmpty then try
        withCheckBudget maxHeartbeats do
          preflightCheck expression box config relation depth
      catch error =>
        if error.isInterrupt then throw error
        pure none
      else pure none
      if preflight == some false then
        throwError "interval checker returned false"
      verifyClosedCheck q(Interval.Expr.checkZero $expression $backend $relation $box $depth = true)
        maxHeartbeats
    catch error =>
      if error.isInterrupt then throw error
      let limit ← resourceLimit? error
      let diagnostic ← try
        withCheckBudget maxHeartbeats do
          if cache.extensions.isEmpty then
            diagnoseFailure expression box config relation depth atoms
          else
            diagnoseRegisteredFailure expression backend box config relation depth atoms
              (← registeredCalls cache.extensions)
      catch diagnosticError =>
        if diagnosticError.isInterrupt then throw diagnosticError
        pure m!"interval could not certify: bounded diagnostics could not complete."
      let exactAdvice := resourceAdvice "the exact-rational attempt" maxHeartbeats exactLimit
      let gridAdvice := resourceAdvice "the binary-grid attempt" maxHeartbeats limit
      throwError "{diagnostic}{exactAdvice}{gridAdvice}"
  -- All arguments are known; assembling the application avoids re-elaborating the closed check.
  let sound := mkAppN (mkConst ``Interval.Expr.checkZero_sound [Level.zero])
    #[functions, q(Int), expression, backend, backendProof,
      relation, box, depth, checked, values, membership]
  let proof ← if strict then do
    let h : Q(Interval.Expr.eval $expression $values $functions < 0) := sound
    let h : Q($lhs - $rhs < 0) := q((Eq.symm $equality) ▸ $h)
    pure q(sub_neg.mp $h)
  else do
    let h : Q(Interval.Expr.eval $expression $values $functions ≤ 0) := sound
    let h : Q($lhs - $rhs ≤ 0) := q((Eq.symm $equality) ▸ $h)
    pure q(sub_nonpos.mp $h)
  closeMainGoal `interval proof

/-- Run `x` with `exponentiation.threshold` at least `2 ^ 20`, the exponent up to which
`interval` evaluates the powers of numerals in its constants. The constants of a goal and of its
hypotheses are data, which the tactic reads exactly, as the kernel reads lists of coefficients;
Lean's default threshold of 256 would leave a bound such as `1 - 2 ^ (-1020 : ℤ)` unread. -/
def withExponentLimit {α : Type} (x : TacticM α) : TacticM α := do
  let threshold := exponentiation.threshold.get (← getOptions)
  withOptions (exponentiation.threshold.set · (max threshold (2 ^ 20))) x

/-- The goal with the binders of its target introduced, so that a bound under binders of any form
is read, and reported, as the comparison that it states. -/
private partial def introBinders (goal : MVarId) : MetaM MVarId := do
  if (← goal.withContext do whnfR (← goal.getType)).isForall then
    introBinders (← goal.intro1P).2
  else return goal

/-- `∀ x, x ∈ Set.Icc lo hi → P x` with its two binders and those of `P x` introduced, for the
boxes. -/
private def introInterval? (goal : MVarId) : MetaM (Option MVarId) := do
  let .forallE _ dom body _ ← whnfR (← goal.getType) | return none
  unless ← isDefEq dom q(ℝ) do return none
  let .forallE _ mem _ _ := body | return none
  let_expr Membership.mem _ _ _ s _ := mem | return none
  unless s.isAppOf ``Set.Icc do return none
  return some (← introBinders goal)

/-- Run `interval` on the main goal: the coefficient route for a bound over a whole domain, then
the boxes, and for a trigonometric polynomial in a free variable the coefficient route again once
the boxes fail for want of bounds on that variable. -/
def run (precision degree depth maxHeartbeats : Nat) (certs : Coeff.Certs) : TacticM Unit := do
  let goal ← getMainGoal
  let verify (p : Lean.Expr) : TacticM Lean.Expr := do
    try verifyClosedCheck p maxHeartbeats
    catch error =>
      if error.isInterrupt then throw error
      let advice := resourceAdvice "the coefficient check" maxHeartbeats (← resourceLimit? error)
      throwError "interval: the kernel refused the coefficient check: {error.toMessageData}{advice}"
  let attempt (route : TacticM Coeff.Outcome) : TacticM (Except Exception Coeff.Outcome) := do
    let saved ← saveState
    try return .ok (← route)
    catch error =>
      if error.isInterrupt then throw error
      saved.restore
      return .error error
  match ← attempt (Coeff.run goal certs verify) with
  | .ok .proved => replaceMainGoal []; return
  | .ok .notMine =>
      if certs.isEmpty then
        if let some boxGoal ← introInterval? goal then
          setGoals [boxGoal]
          close precision degree depth maxHeartbeats
          return
  | .error error =>
      -- a bound on a whole interval may still follow from boxes
      if certs.isEmpty then
        if let some boxGoal ← introInterval? goal then
          let saved ← saveState
          setGoals [boxGoal]
          try close precision degree depth maxHeartbeats; return
          catch boxError =>
            if boxError.isInterrupt then throw boxError
            saved.restore
            throwError "{error.toMessageData}\nThe boxes did not prove it either: \
              {boxError.toMessageData}"
      throw error
  unless certs.isEmpty do
    match ← attempt (Coeff.runFree goal certs verify) with
    | .ok .proved => replaceMainGoal []; return
    | .ok .notMine => throwError "interval: `lower` and `upper` are certificates for a bound on \
        a polynomial or series over its whole domain, and this goal is not one"
    | .error error => throw error
  try
    liftMetaTactic1 fun goal => return some (← introBinders goal)
    close precision degree depth maxHeartbeats
  catch boxError =>
    if boxError.isInterrupt then throw boxError
    match ← attempt (Coeff.runFree goal certs verify) with
    | .ok .proved => replaceMainGoal []
    | .ok .notMine => throw boxError
    | .error error => throwError "{boxError.toMessageData}\nThe coefficient route did not prove \
        it either: {error.toMessageData}"

end FloatLib.Numerics.Interval.Tactic

/--
Prove a real or nonnegative-real inequality from rational bounds in the local context. Importing
`FloatLib.Tactic.Interval.Constraints` (included in `FloatLib.Numerics`) also enables proofs by
refutation and by a real witness.

`interval (precision := 64) (degree := 16) (depth := 8)` uses a binary endpoint grid with 64
fractional bits, degree-16 elementary enclosures, and at most eight midpoint subdivisions along any
branch on the inequality route; these are its defaults. On this route each verification attempt
and the failure diagnostics get `maxHeartbeats := 20000` apiece, in thousands of heartbeats, even
when the surrounding declaration disables heartbeat limits.

Algebraic goals first use exact rational endpoints without subdivision, which keeps equality at
non-dyadic hypothesis bounds. Rational constants are read exactly, with powers of numerals up to
the exponent `2 ^ 20` evaluated, above Lean's default `exponentiation.threshold`. For arithmetic
without registered calls, an advisory executable check rejects failing binary-grid leaves before
kernel reduction. Registered calls go straight to bounded kernel reduction, and every successful
proof requires kernel verification. Concrete finite sums and matrix expressions are expanded
automatically, pointwise bounds such as `∀ i, x i ∈ Set.Icc 0 1` included, and norms use the
instances selected in the goal.

Each enclosure has an accepted domain, which is a condition on the computed enclosure and not on the
real function:

* division needs a denominator enclosure that excludes zero,
* the logarithm needs an argument enclosure with a positive lower endpoint, and the square root one
  with a nonnegative lower endpoint,
* inverse sine and cosine need an argument enclosure inside `[-1, 1]`, and tangent a cosine
  enclosure that excludes zero,
* real powers need a strictly positive base, and `Real.logb` needs positive base and argument
  enclosures with zero outside the enclosure of the logarithm of the base,
* inverse hyperbolic cosine needs a lower endpoint of at least one, and inverse hyperbolic
  tangent needs both endpoints strictly between `-1` and `1`.

A product with a factor that is exactly zero, and a quotient with such a numerator, need no
enclosure of the other operand: their value is zero.

A failure restores the original proof state and names the operation whose enclosure was rejected or
the bound that wasn't small enough. It suggests a larger `maxHeartbeats`, naming the attempt, only
when kernel verification of that attempt ran out of its heartbeat budget.

For supported whole-domain polynomial goals, the tactic tries coefficient bounds before boxes:

* `∀ u : ℝ, lo ≤ S u`, `S u ≤ hi`, `|S u| ≤ c` and the strict versions, for a trigonometric
  polynomial `S` with cosine and sine terms,
* the same under `∀ x ∈ Set.Icc lo hi` for a polynomial in `x` or a Chebyshev series at a point of
  `[-1, 1]`,
* `∀ z : ℂ, ‖z‖ = 1 → ‖p z‖ ≤ c` or `c ≤ ‖p z‖` for a polynomial with Gaussian rational
  coefficients.

Without options the coefficients alone give the bound, the constant term plus or minus the sum of
the absolute values of the others. `(lower := h)` and `(upper := h)` take a sum-of-squares
certificate for that side: a list of integers, a file of integers next to the source, or a pair
`(p, q)` for a factor `p + i q`. `scripts/coeff_cert.py` writes them. On an interval the boxes run
when the coefficients fail, and a trigonometric polynomial in a free variable goes to the
coefficients when the boxes find no bounds for it.

With the constraints module imported, a goal other than a single `≤` or `<` under its binders
goes to the constraint route. It looks for a contradiction amongst the hypotheses and the negated
goal. For `∃ x : ℝ, P x` it first tries real variables from the context, their neighbors at
distance one, and a bounded list of rational candidates. A candidate succeeds only with a proof
of `P` at that value; failure to find one is not a proof of nonexistence.

The constraint search defaults to `depth := 40` cuts per branch and `boxes := 20000` boxes.
`cut := [(x, c)]` requests an initial cut at `c`; `box := [(x, lo, hi)]` asks the tactic to prove
the stated bounds first. `facts := [h]` supplies facts for arithmetic, and `ball` takes triples
`(x, center, radius)` with `form` giving the upper triangle of a quadratic form by rows.
`boxes`, `cut`, `box`, `facts`, `ball` and `form` select this route even for a single inequality.
Without them, an inequality first uses the route described above. On ordinary failure without
`lower` or `upper`, it tries a constraint search with 2,000 boxes and depth 40. An explicit
`depth` applies to the first search, not this fallback. If neither route succeeds, it reports
the original inequality diagnostic. When checking a refutation certificate,
the tactic adds 200 heartbeats per leaf box to `maxHeartbeats`, not per attempted search step.
-/
syntax (name := interval) "interval" (ppSpace "(" ident " := " term ")")* : tactic

/--
Run `interval` on an inequality goal with the given options: the coefficient route and the boxes
of `Tactic.run`. A failure restores the proof state.
-/
def FloatLib.Numerics.Interval.Tactic.evalInequality (option : Array Ident) (value : Array Term) :
    TacticM Unit := do
  let mut precision := 64
  let mut degree := 16
  let mut depth := 8
  let mut maxHeartbeats := 20000
  let mut certs : FloatLib.Numerics.Interval.Tactic.Coeff.Certs := {}
  let mut seen : Array Name := #[]
  for option in option, value in value do
    let key := option.getId.eraseMacroScopes
    if seen.contains key then
      throwErrorAt option "duplicate interval option {key}"
    seen := seen.push key
    let term : Term := ⟨value⟩
    let number : Option Nat := value.raw.isNatLit?
    match key, number with
    | `precision, some v => precision := v
    | `degree, some v => degree := v
    | `depth, some v => depth := v
    | `maxHeartbeats, some v =>
      maxHeartbeats := v
      if maxHeartbeats == 0 then
        throwErrorAt value "interval maxHeartbeats must be positive"
    | `precision, none | `degree, none | `depth, none | `maxHeartbeats, none =>
      throwErrorAt value "interval {key} must be a natural number literal"
    | `lower, _ => certs := { certs with lower := some term }
    | `upper, _ => certs := { certs with upper := some term }
    | _, _ =>
      throwErrorAt option "expected precision, degree, depth, maxHeartbeats, lower, or upper"
  let saved ← saveState
  discard <| tryFinally'
    (FloatLib.Numerics.Interval.Tactic.run precision degree depth maxHeartbeats certs)
    (fun result => unless result.isSome do saved.restore)

elab_rules : tactic
  | `(tactic| interval $[($option:ident := $value:term)]*) =>
    FloatLib.Numerics.Interval.Tactic.withExponentLimit <|
      FloatLib.Numerics.Interval.Tactic.evalInequality option value
