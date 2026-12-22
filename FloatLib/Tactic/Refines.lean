/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import Lean.Meta.Eval
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
public meta import FloatLib.Util.Provenance
public meta import FloatLib.Numerics.Refine.Search
public import FloatLib.Numerics.Refine.Search

/-!
# Proving and refuting refinement between arithmetic profiles

`decide_refines` closes a goal `Profile.Refines S A P Q`, its negation, or `Profile.Meets S A P run`
for closed formats and profiles, also when the goal is stated through reducible definitions, or
fails with the comparison of the two profiles:

* refinement is proved by `Profile.refines_of_check` from `P.check Q`, in every pair of formats;
* non-refinement is proved by `Profile.not_refines_of_counterexample?` at the first probe input
  that the search finds (`Profile.refutation?` of `Profile.refutingProbe? S A P Q`), which searches
  the operations in order up to the first refutation. The kernel evaluates the roundings at that
  input. Where no operation is refuted, the comparison in the error is written from that search;
* `Meets` is proved by `Profile.meets_of_meets?` at every input, when the words of `S` are the
  positions `Fin n` of a list, as those of a `Table` are. `Contract.allows?` decides what a
  contract allows (`Contract.allows?_iff`), also under stochastic rounding. The tactic first
  evaluates `Profile.meets?` when it can, and says so where it is false; when the implementation
  or the formats are not compiled code (a noncomputable implementation, a module imported without
  `meta`), the kernel alone checks every input. For another format, such as a binary one, the
  tactic says that it cannot list the inputs.

Neither check of refinement is complete, so a refinement can hold and still fail to be proved.

`#refines P, Q in A` searches each operation once (`Profile.refutingProbe? A A P Q`), prints the
comparison that `Profile.compare` writes from that search, one entry per operation with the
contract fields that differ and the counterexample, and then proves refinement, proves
non-refinement at the first input that search found (`Profile.refutation?`), or says that neither
the check nor the search settles it. It prints the comparison before it builds the proof, and the
verdict after the kernel has checked the proof as an auxiliary theorem; a proof that fails stops
the command with its error.

The terms are evaluated as compiled code to choose the proof, so the modules that define them must
be the current one or be imported with `meta import` (or with `import FloatLib`, which does so for
the library's own). A term evaluated this way that uses an axiom beyond `propext`,
`Classical.choice` and `Quot.sound` is refused, as `#eval` refuses `sorry`, and the tactic or the
command then fails, except for `Meets`, which the kernel then checks alone. The profiles are always
evaluated, and the formats whenever a comparison is printed or a refutation is searched; for `Meets`
the formats, the profile and the implementation are evaluated when they can be. A proof of
refinement by `Profile.refines_of_check` evaluates the profiles only and holds in every pair of
formats, so `decide_refines` gives it for formats that use other axioms too, and `#print axioms`
then lists them.

Compiled code checks no heartbeats, but what it allocates counts toward the heartbeats of the step
that runs it, and so does what the kernel allocates when it checks a `decide +kernel` proof. So each
evaluation and each step of a proof starts with the budget of `maxHeartbeats` afresh, and a kernel
check is the last work of its step: the budget bounds each elaboration step but not the
evaluations and the search, which no heartbeat limit stops.
-/

public section

namespace FloatLib.Numerics.Refine.Command

open Lean Elab Meta Term Tactic

/-- Close `Profile.Refines S A P Q`, its negation, or `Profile.Meets` of a table format, by
computation; see the module docs. -/
syntax (name := decideRefines) "decide_refines" : tactic

/-- Compare the profiles `P` and `Q` in the format `A` and prove whether `P` refines `Q`. -/
syntax (name := refinesCmd) "#refines " term ", " term " in " term : command

/-- Evaluate for `tool` a closed expression of type `type` that uses no axiom beyond
`Provenance.standardAxioms`. A term that does could crash the evaluator, as one with a placeholder
proof does. The evaluation starts with the heartbeat budget afresh (see the module docs), and a
function it gives runs as compiled code at each call. -/
private meta def evalClosed (α : Type) (type : Expr) (tool description : String) (e : Expr) :
    MetaM α := withCurrHeartbeats do
  let e ← instantiateMVars e
  if e.hasFVar || e.hasMVar then
    throwError "{tool}: {description} must be closed, but it is{indentExpr e}"
  for c in e.getUsedConstants do
    if (← collectAxioms c).any (· ∉ FloatLib.Numerics.Provenance.standardAxioms) then
      throwError m!"{tool}: {description} use an axiom beyond the standard three \
        through {.ofConstName c}"
  unsafe evalExpr α type e

/-- `Op → Option ℕ`, the type of a search of each operation. -/
private meta def searchType : MetaM Expr :=
  mkArrow (mkConst ``Op) (mkApp (mkConst ``Option [0]) (mkConst ``Nat))

/-- The search of each operation, `Profile.refutingProbe? S A P Q`, as a function: each call
searches one operation, as compiled code. -/
private meta def search (tool : String) (S A P Q : Expr) : MetaM (Op → Option ℕ) := do
  evalClosed (Op → Option ℕ) (← searchType) tool "the formats and the profiles"
    (mkApp4 (mkConst ``Profile.refutingProbe?) S A P Q)

/-- The comparison `Profile.compare S A P Q`, as a function of what the search of each operation
found. -/
private meta def compareText (tool : String) (S A P Q : Expr) :
    MetaM ((Op → Option ℕ) → String) := do
  evalClosed ((Op → Option ℕ) → String) (← mkArrow (← searchType) (mkConst ``String)) tool
    "the formats and the profiles" (mkApp4 (mkConst ``Profile.compare) S A P Q)

/-- Whether `Profile.check P Q` holds. -/
private meta def checkProfiles (tool : String) (P Q : Expr) : MetaM Bool :=
  evalClosed Bool (mkConst ``Bool) tool "the profiles" (mkApp2 (mkConst ``Profile.check) P Q)

/-- Close the main goal with `proof`, whose one hole `?_` is a computation, and the hole with
`decide +kernel`, each step with the heartbeat budget afresh. The kernel's allocations count toward
the step that runs it, so the kernel check is the last work of its step. -/
private meta def refineDecide (proof : Term) : TacticM Unit := do
  withCurrHeartbeats <| evalTactic (← `(tactic| refine $proof))
  withCurrHeartbeats <| evalTactic (← `(tactic| decide +kernel))

/-- Prove `Profile.Refines S A P Q` from `P.check Q`. -/
private meta def proveRefines : TacticM Unit := do
  withCurrHeartbeats <| evalTactic (← `(tactic| exact Profile.refines_of_check (by decide) _ _))

/-- Prove its negation from the counterexample at the `i`-th probe tuple of `op`, which the kernel
evaluates. -/
private meta def proveRefutation (op : Op) (i : ℕ) : TacticM Unit := do
  let op := mkIdent (``Op ++ Name.mkSimple op.name)
  refineDecide (← `(Profile.not_refines_of_counterexample? (op := $op)
    (x := probeTuple _ $op $(quote i)) ?_))

/-- Prove `Profile.Refines S A P Q` or its negation. A negation is searched operation by operation
up to the first refutation; where there is none, every operation's search found nothing, and the
comparison in the error is written from that. -/
private meta def decideRefinement (negated : Bool) (S A P Q : Expr) : TacticM Unit := do
  if !negated then
    unless ← checkProfiles "decide_refines" P Q do
      throwError "decide_refines: the check fails\n\
        {(← compareText "decide_refines" S A P Q) (← search "decide_refines" S A P Q)}"
    proveRefines
  else
    let some (op, i) := Profile.refutation? (← search "decide_refines" S A P Q)
      | throwError "decide_refines: the search found no counterexample at the probe inputs\n\
          {(← compareText "decide_refines" S A P Q) fun _ => none}"
    proveRefutation op i

/-- Prove the goal `Profile.Refines S A P Q`, its negation, or `Profile.Meets S A P run`, also when
it is stated through reducible definitions. -/
private meta def decideRefinesCore : TacticM Unit := withMainContext do
  let target ← whnfR (← instantiateMVars (← getMainTarget))
  let (negated, body) ← match target.not? with
    | some p => pure (true, ← whnfR p)
    | none => pure (false, target)
  replaceMainGoal [← (← getMainGoal).replaceTargetDefEq (if negated then mkNot body else body)]
  match body.getAppFnArgs with
  | (``Profile.Refines, #[S, A, P, Q]) => decideRefinement negated S A P Q
  | (``Profile.Meets, #[S, A, P, run]) =>
      if negated then
        throwError "decide_refines: refute `Meets` with `Profile.not_meets_of_violates`"
      let words ← whnf (mkApp (mkConst ``Arithmetic.Word) S)
      unless words.isAppOfArity ``Fin 1 do
        throwError "decide_refines: `Meets` is decided by checking every input, which needs \
          operand words that are the positions of a list, as those of a `Table` are; the words of\
          {indentExpr S}\nare not"
      let every := mkApp (mkConst ``List.finRange) words.appArg!
      -- Terms that are not compiled code cannot be evaluated; the kernel then checks alone.
      let meets ← try
          some <$> evalClosed Bool (mkConst ``Bool) "decide_refines"
            "the formats, the profile and the implementation"
            (mkApp5 (mkConst ``Profile.meets?) S A P run every)
        catch _ => pure none
      if meets == some false then
        throwError "decide_refines: `Profile.meets?` is false: at some input the implementation \
          returns a result that `Contract.allows?` does not accept"
      refineDecide (← `(Profile.meets_of_meets? List.mem_finRange ?_))
  | _ => throwError
      "decide_refines: the goal is not `Profile.Refines`, its negation or `Profile.Meets`"

/-- The `decide_refines` tactic. -/
@[tactic decideRefines] meta def evalDecideRefines : Tactic := fun _ => decideRefinesCore

open Command in
/-- The `#refines` command. -/
@[command_elab refinesCmd] meta def elabRefines : CommandElab
  | `(#refines $p, $q in $a) => liftTermElabM do
      let A ← elabTermEnsuringType a (mkConst ``Arithmetic)
      let P ← elabTermEnsuringType p (mkConst ``Profile)
      let Q ← elabTermEnsuringType q (mkConst ``Profile)
      synthesizeSyntheticMVarsNoPostponing
      -- Fields proved by tactics, such as those of `FloatFormat.ieee 3 3`, are assigned
      -- metavariables until instantiated; the goal of the auxiliary theorem must have none.
      let A ← instantiateMVars A
      let P ← instantiateMVars P
      let Q ← instantiateMVars Q
      -- One search of each operation, for the comparison and the proof.
      let searchOp ← search "#refines" A A P Q
      let results := Op.all.map fun op => (op, searchOp op)
      let found (op : Op) : Option ℕ := (results.lookup op).join
      -- Printed first, so that it shows also when the proof fails.
      logInfo ((← compareText "#refines" A A P Q) found)
      let refines := mkApp4 (mkConst ``Profile.Refines) A A P Q
      -- The proof is built by the steps of `decide_refines`, without its search.
      let prove (goal : Expr) (steps : TacticM Unit) : TermElabM Unit := Term.withoutErrToSorry do
        let proof ← mkFreshExprMVar goal
        let rest ← Tactic.run proof.mvarId! steps
        withCurrHeartbeats do
          let proof ← instantiateMVars proof
          if !rest.isEmpty || proof.hasSorry || proof.hasMVar then
            throwError "#refines: the proof of{indentExpr goal}\ndid not complete"
          -- The kernel checks the whole proof as an auxiliary lemma, synchronously, before the
          -- command reports the verdict.
          discard <| withOptions (Elab.async.set · false) <|
            mkAuxLemma [] goal proof (cache := false)
      let verdict ←
        if ← checkProfiles "#refines" P Q then
          prove refines proveRefines
          pure "The first refines the second (proved by `Profile.refines_of_check`)."
        else if let some (op, i) := Profile.refutation? found then
          prove (mkNot refines) (proveRefutation op i)
          pure "The first does not refine the second \
            (proved by `Profile.not_refines_of_counterexample?`)."
        else
          pure "Not settled: the check fails and the search found no counterexample at the probe \
            inputs."
      logInfo verdict
  | _ => throwUnsupportedSyntax

end FloatLib.Numerics.Refine.Command
