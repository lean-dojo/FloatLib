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
for closed formats and profiles, or fails with the comparison of the two profiles:

* refinement is proved by `Profile.refines_of_check` from `P.check Q`, in every pair of formats;
* non-refinement is proved by `Profile.not_refines_of_counterexample?` at the first probe input
  that `Profile.refutation?` finds. The kernel evaluates the roundings at that input;
* `Meets` is proved by `Profile.meets_of_meets?` at every input, when `S` is the arithmetic of a
  `Table`, whose words are all listed.

Neither check of refinement is complete, so a refinement can hold and still fail to be proved.

`#refines P, Q in A` prints `Profile.compare A A P Q`, one entry per operation with the contract
fields that differ and the counterexample, and then proves refinement, proves non-refinement, or
says that neither check settles it. The kernel checks the proof of the verdict as an auxiliary
theorem before the command reports it, and a proof that fails stops the command with its error.

The formats and the profiles are evaluated as compiled code to choose the proof, so the modules
that define them must be the current one or be imported with `meta import` (or with `import
FloatLib`, which does so for the library's own). Terms that use an axiom beyond `propext`,
`Classical.choice` and `Quot.sound` are refused, as `#eval` refuses `sorry`.
-/

public section

namespace FloatLib.Numerics.Refine.Command

open Lean Elab Meta Term Tactic

/-- Close `Profile.Refines S A P Q`, its negation, or `Profile.Meets` of a table format, by
computation; see the module docs. -/
syntax (name := decideRefines) "decide_refines" : tactic

/-- Compare the profiles `P` and `Q` in the format `A` and prove whether `P` refines `Q`. -/
syntax (name := refinesCmd) "#refines " term ", " term " in " term : command

/-- Evaluate a closed expression of type `type` that uses no axiom beyond
`Provenance.standardAxioms`. A term that does could crash the evaluator, as one with a placeholder
proof does. -/
private meta def evalClosed (α : Type) (type : Expr) (description : String) (e : Expr) :
    MetaM α := do
  let e ← instantiateMVars e
  if e.hasFVar || e.hasMVar then
    throwError "decide_refines: {description} must be closed, but it is{indentExpr e}"
  for c in e.getUsedConstants do
    if (← collectAxioms c).any (· ∉ FloatLib.Numerics.Provenance.standardAxioms) then
      throwError m!"decide_refines: {description} use an axiom beyond the standard three \
        through {.ofConstName c}"
  unsafe evalExpr α type e

/-- `Option (Op × ℕ)`, the type of `Profile.refutation?`. -/
private meta def refutationType : Expr :=
  mkApp (mkConst ``Option [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Op) (mkConst ``Nat))

/-- The comparison text of `Profile.compare`. -/
private meta def compareText (S A P Q : Expr) : MetaM String :=
  evalClosed String (mkConst ``String) "the profiles" (mkApp4 (mkConst ``Profile.compare) S A P Q)

/-- Prove `Profile.Refines S A P Q` or its negation. -/
private meta def decideRefinement (negated : Bool) (S A P Q : Expr) : TacticM Unit := do
  let check ← evalClosed Bool (mkConst ``Bool) "the profiles" (mkApp2 (mkConst ``Profile.check) P Q)
  if !negated then
    unless check do
      throwError "decide_refines: the check fails\n{← compareText S A P Q}"
    evalTactic (← `(tactic| exact Profile.refines_of_check (by decide) _ _))
  else
    let refutation : Option (Op × ℕ) ← evalClosed (Option (Op × ℕ)) refutationType "the profiles"
      (mkApp4 (mkConst ``Profile.refutation?) S A P Q)
    let some (op, i) := refutation
      | throwError "decide_refines: no probe input refutes refinement\n{← compareText S A P Q}"
    let op := mkIdent (``Op ++ Name.mkSimple op.name)
    evalTactic (← `(tactic|
      exact Profile.not_refines_of_counterexample? (op := $op) (x := probeTuple _ $op $(quote i))
        (by decide +kernel)))

/-- Prove the goal `Profile.Refines S A P Q`, its negation, or `Profile.Meets S A P run`. -/
private meta def decideRefinesCore : TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let (negated, body) := match target.not? with
    | some p => (true, p)
    | none => (false, target)
  match body.getAppFnArgs with
  | (``Profile.Refines, #[S, A, P, Q]) => decideRefinement negated S A P Q
  | (``Profile.Meets, #[_, _, _, _]) =>
      if negated then
        throwError "decide_refines: refute `Meets` with `Profile.not_meets_of_violates`"
      evalTactic (← `(tactic| exact Profile.meets_of_meets? List.mem_finRange (by decide +kernel)))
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
      let report ← compareText A A P Q
      let check ← evalClosed Bool (mkConst ``Bool) "the profiles"
        (mkApp2 (mkConst ``Profile.check) P Q)
      let refutation : Option (Op × ℕ) ← evalClosed (Option (Op × ℕ)) refutationType
        "the profiles" (mkApp4 (mkConst ``Profile.refutation?) A A P Q)
      let refines := mkApp4 (mkConst ``Profile.Refines) A A P Q
      let prove (goal : Expr) : TermElabM Unit := Term.withoutErrToSorry do
        let proof ← elabTermEnsuringType (← `(by decide_refines)) goal
        synthesizeSyntheticMVarsNoPostponing
        let proof ← instantiateMVars proof
        if proof.hasSorry || proof.hasMVar then
          throwError "#refines: the proof of{indentExpr goal}\ndid not complete"
        -- The kernel checks the whole proof as an auxiliary lemma, synchronously, before the
        -- command reports the verdict.
        discard <| withOptions (Elab.async.set · false) <| mkAuxLemma [] goal proof (cache := false)
      let verdict ←
        if check then
          prove refines
          pure "The first refines the second (proved by `Profile.refines_of_check`)."
        else if refutation.isSome then
          prove (mkNot refines)
          pure "The first does not refine the second \
            (proved by `Profile.not_refines_of_counterexample?`)."
        else
          pure "Not settled: the check fails and no probe input refutes refinement."
      logInfo m!"{report}\n{verdict}"
  | _ => throwUnsupportedSyntax

end FloatLib.Numerics.Refine.Command
