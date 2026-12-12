/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.MixedError.Basic

public import Mathlib.Tactic.TypeStar

/-!
# Error bounds through list loops

A loop `input.foldl step initial` is analyzed by bounding one step for a symbolic accumulator whose
error against its reference is given, and these lemmas carry that step bound through the whole
traversal, in its own order. A step's conditions are required only at the states the loop visits
(`List.AllSteps`) and never at every possible accumulator. Accumulated budgets are the recurrences
`List.foldError`, `List.foldRelative` and `List.foldAbsolute`, run alongside the loop. They are
the scalar and paired cases of `List.foldBudget`: `foldError` uses it directly, and unfolding
the paired step gives the same two projections as `foldRelative` and `foldAbsolute`. The latter
two expose `List.foldl` after one unfolding, so a proof can rewrite just the public budget.
The proofs of `List.fold_error` and
`List.fold_mixedError` use `List.fold_relation` to carry their error bounds. If every step keeps
zero budgets zero, the whole traversal does too (`List.foldBudgets_eq_zero`). Arrays, vectors
and loops over `Fin n` reach these lemmas through their list traversals.
-/

@[expose] public section

namespace List

open FloatLib.Numerics

variable {α β γ ρ κ : Type*}

/-- A condition holds at every step of this execution, before the step advances the
accumulator. -/
def AllSteps (step : α → β → α) (condition : α → β → Prop) : α → List β → Prop
  | _, [] => True
  | state, value :: rest => condition state value ∧ AllSteps step condition (step state value) rest

/-- The visited conditions are decidable when each condition is. -/
instance AllSteps.instDecidable (step : α → β → α) (condition : α → β → Prop)
    [∀ state value, Decidable (condition state value)] :
    ∀ (initial : α) (input : List β), Decidable (AllSteps step condition initial input)
  | _, [] => inferInstanceAs (Decidable True)
  | state, value :: rest =>
      have := AllSteps.instDecidable step condition (step state value) rest
      inferInstanceAs (Decidable (condition state value ∧ _))

/-- An invariant need only be preserved at the steps whose conditions hold. -/
theorem AllSteps.invariant {step : α → β → α} {condition : α → β → Prop} {invariant : α → Prop}
    {initial : α} {input : List β} (hvalid : AllSteps step condition initial input)
    (hinit : invariant initial)
    (hstep : ∀ state value, condition state value → invariant state →
      invariant (step state value)) : invariant (input.foldl step initial) := by
  induction input generalizing initial with
  | nil => exact hinit
  | cons value rest ih => exact ih hvalid.2 (hstep _ _ hvalid.1 hinit)

/-- Two conditions at the visited steps hold together. -/
theorem AllSteps.and {step : α → β → α} {condition other : α → β → Prop} {initial : α}
    {input : List β} (hcondition : AllSteps step condition initial input)
    (hother : AllSteps step other initial input) :
    AllSteps step (fun state value => condition state value ∧ other state value) initial input := by
  induction input generalizing initial with
  | nil => trivial
  | cons value rest ih => exact ⟨⟨hcondition.1, hother.1⟩, ih hcondition.2 hother.2⟩

/-- The conditions at the visited steps of a loop extended by one element. -/
theorem allSteps_append_singleton (step : α → β → α) (condition : α → β → Prop) (initial : α)
    (input : List β) (value : β) :
    AllSteps step condition initial (input ++ [value]) ↔
      AllSteps step condition initial input ∧ condition (input.foldl step initial) value := by
  induction input generalizing initial with
  | nil => simp [AllSteps]
  | cons head rest ih => simp [AllSteps, ih, and_assoc]

/-- Conditions that do not read auxiliary state can be checked on the original accumulator. -/
theorem AllSteps.of_map (step : α → β → α) (condition : α → β → Prop) (initial : α)
    (input : List β) (interpret : α → γ) (step' : γ → β → γ) (condition' : γ → β → Prop)
    (hstep : ∀ state value, interpret (step state value) = step' (interpret state) value)
    (hcondition : ∀ state value, condition state value = condition' (interpret state) value)
    (hvalid : AllSteps step' condition' (interpret initial) input) :
    AllSteps step condition initial input := by
  induction input generalizing initial with
  | nil => trivial
  | cons value rest ih =>
      refine ⟨(hcondition initial value).symm ▸ hvalid.1, ih (step initial value) ?_⟩
      rw [hstep]
      exact hvalid.2

/-- A condition that holds everywhere holds at the visited steps. -/
theorem AllSteps.of_forall (step : α → β → α) (condition : α → β → Prop) (initial : α)
    (input : List β) (hcondition : ∀ state value, condition state value) :
    AllSteps step condition initial input := by
  induction input generalizing initial with
  | nil => trivial
  | cons value rest ih => exact ⟨hcondition _ _, ih _⟩

/-- A property that holds of the accumulator before a step whenever it holds after it, such as
finiteness under IEEE addition, holds after every visited step once it holds of the result of
the loop. -/
theorem AllSteps.of_foldl {step : α → β → α} (property : α → Prop)
    (hstep : ∀ state value, property (step state value) → property state) (initial : α)
    (input : List β) (hfinal : property (input.foldl step initial)) :
    AllSteps step (fun state value => property (step state value)) initial input := by
  have hbefore : ∀ (rest : List β) (state : α), property (rest.foldl step state) →
      property state := by
    intro rest
    induction rest with
    | nil => exact fun _ h => h
    | cons value rest ih => exact fun state h => hstep _ _ (ih _ h)
  induction input generalizing initial with
  | nil => trivial
  | cons value rest ih => exact ⟨hbefore rest _ hfinal, ih _ hfinal⟩

/-- A property of the accumulator that every step keeps holds of the result of the loop. -/
theorem foldl_induction {step : α → β → α} {initial : α} {input : List β} (motive : α → Prop)
    (hinit : motive initial) (hstep : ∀ state value, motive state → motive (step state value)) :
    motive (input.foldl step initial) :=
  AllSteps.invariant (condition := fun _ _ => True) (AllSteps.of_forall _ _ _ _ fun _ _ => trivial)
    hinit fun state value _ => hstep state value

/-- One iteration of a loop together with its shadow state and its budgets. -/
def relationFoldStep (step : α → β → α) (reference : ρ → β → ρ)
    (budget : α → ρ → κ → β → κ) (state : α × ρ × κ) (value : β) : α × ρ × κ :=
  (step state.1 value, reference state.2.1 value, budget state.1 state.2.1 state.2.2 value)

/-- The budgets that `relationFoldStep` accumulates in the loop's own traversal order. -/
def foldBudget (step : α → β → α) (reference : ρ → β → ρ) (budget : α → ρ → κ → β → κ)
    (initial : α) (shadow : ρ) (budgets : κ) (input : List β) : κ :=
  (input.foldl (relationFoldStep step reference budget) (initial, shadow, budgets)).2.2

/-- The first two components of the loop that `relationFoldStep` runs are the loop itself and its
shadow loop. -/
theorem foldl_relationFoldStep (step : α → β → α) (reference : ρ → β → ρ)
    (budget : α → ρ → κ → β → κ) (initial : α) (shadow : ρ) (budgets : κ) (input : List β) :
    input.foldl (relationFoldStep step reference budget) (initial, shadow, budgets) =
      (input.foldl step initial, input.foldl reference shadow,
        foldBudget step reference budget initial shadow budgets input) := by
  unfold foldBudget
  induction input generalizing initial shadow budgets with
  | nil => rfl
  | cons value _ ih => exact ih _ _ _

/-- A relation between a loop's state, its shadow state and its budgets that one step preserves
holds after the loop when the condition holds at every visited state. -/
theorem fold_relation (step : α → β → α) (reference : ρ → β → ρ)
    (budget : α → ρ → κ → β → κ) (relation : α → ρ → κ → Prop)
    (condition : α → ρ → κ → β → Prop) (initial : α) (shadow : ρ) (budgets : κ)
    (input : List β) (hinit : relation initial shadow budgets)
    (hstep : ∀ state realState budgets value, condition state realState budgets value →
      relation state realState budgets →
      relation (step state value) (reference realState value)
        (budget state realState budgets value))
    (hvalid : AllSteps (relationFoldStep step reference budget)
      (fun state value => condition state.1 state.2.1 state.2.2 value) (initial, shadow, budgets)
      input) :
    relation (input.foldl step initial) (input.foldl reference shadow)
      (foldBudget step reference budget initial shadow budgets input) := by
  have final := hvalid.invariant (invariant := fun state => relation state.1 state.2.1 state.2.2)
    hinit fun state value => hstep state.1 state.2.1 state.2.2 value
  rw [foldl_relationFoldStep] at final
  exact final

/-- A budget fixed by every update at its initial value stays there throughout the loop. -/
theorem foldBudget_eq_of_fixed (step : α → β → α) (reference : ρ → β → ρ)
    (budget : α → ρ → κ → β → κ) (initial : α) (shadow : ρ) (fixed : κ) (input : List β)
    (hfixed : ∀ state ref value, budget state ref fixed value = fixed) :
    foldBudget step reference budget initial shadow fixed input = fixed := by
  apply foldl_induction (step := relationFoldStep step reference budget)
    (initial := (initial, shadow, fixed)) (input := input) (fun state => state.2.2 = fixed) rfl
  intro state value ih
  change budget state.1 state.2.1 state.2.2 value = fixed
  rw [ih, hfixed]

/-- One iteration of absolute-error propagation: the original step, the real reference and
the error budget. -/
def foldStep (step : α → β → α) (reference : ℝ → β → ℝ) (error : α → ℝ → ℝ → β → ℝ)
    (state : α × ℝ × ℝ) (value : β) : α × ℝ × ℝ :=
  relationFoldStep step reference error state value

/-- The absolute error accumulated in the loop's own traversal order. -/
def foldError (step : α → β → α) (reference : ℝ → β → ℝ) (error : α → ℝ → ℝ → β → ℝ)
    (initial : α) (initialReference initialError : ℝ) (input : List β) : ℝ :=
  foldBudget step reference error initial initialReference initialError input

/-- A step that keeps the incoming budget keeps it through the whole loop. -/
@[simp] theorem foldError_identity (step : α → β → α) (reference : ℝ → β → ℝ) (initial : α)
    (initialReference initialError : ℝ) (input : List β) :
    foldError step reference (fun _ _ error _ => error) initial initialReference initialError
      input = initialError :=
  foldBudget_eq_of_fixed step reference _ initial initialReference initialError input
    fun _ _ _ => rfl

/-- Lift a bound on one step through a list loop, including the initial error. -/
theorem fold_error (observe : α → ℝ) (step : α → β → α) (reference : ℝ → β → ℝ)
    (error : α → ℝ → ℝ → β → ℝ) (condition : α → ℝ → ℝ → β → Prop)
    (initial : α) (initialReference initialError : ℝ) (input : List β)
    (hinit : |observe initial - initialReference| ≤ initialError)
    (hstep : ∀ state realValue budget value, condition state realValue budget value →
      |observe state - realValue| ≤ budget →
      |observe (step state value) - reference realValue value| ≤
        error state realValue budget value)
    (hvalid : AllSteps (foldStep step reference error)
      (fun state value => condition state.1 state.2.1 state.2.2 value)
      (initial, initialReference, initialError) input) :
    |observe (input.foldl step initial) - input.foldl reference initialReference| ≤
      foldError step reference error initial initialReference initialError input :=
  fold_relation step reference error (fun state ref budget => |observe state - ref| ≤ budget)
    condition initial initialReference initialError input hinit hstep hvalid

/-- Update two budgets together, reading both from the same state before the step. -/
def pairedBudget (left : α → ρ → κ → γ → β → κ) (right : α → ρ → κ → γ → β → γ)
    (state : α) (ref : ρ) (budgets : κ × γ) (value : β) : κ × γ :=
  (left state ref budgets.1 budgets.2 value, right state ref budgets.1 budgets.2 value)

/-- One iteration of mixed-error propagation: the original step, the real reference, and the
relative and absolute parts of the error. -/
def mixedFoldStep (step : α → β → α) (reference : ℝ → β → ℝ)
    (relative absolute : α → ℝ → ℝ → ℝ → β → ℝ) (state : α × ℝ × ℝ × ℝ) (value : β) :
    α × ℝ × ℝ × ℝ :=
  dsimp% only [relationFoldStep, pairedBudget]
    relationFoldStep step reference (pairedBudget relative absolute) state value

/-- The relative error accumulated in the loop's own traversal order. -/
def foldRelative (step : α → β → α) (reference : ℝ → β → ℝ)
    (relative absolute : α → ℝ → ℝ → ℝ → β → ℝ) (initial : α)
    (initialReference initialRelative initialAbsolute : ℝ) (input : List β) : ℝ :=
  (input.foldl (mixedFoldStep step reference relative absolute)
    (initial, initialReference, initialRelative, initialAbsolute)).2.2.1

/-- The absolute error accumulated in the loop's own traversal order. -/
def foldAbsolute (step : α → β → α) (reference : ℝ → β → ℝ)
    (relative absolute : α → ℝ → ℝ → ℝ → β → ℝ) (initial : α)
    (initialReference initialRelative initialAbsolute : ℝ) (input : List β) : ℝ :=
  (input.foldl (mixedFoldStep step reference relative absolute)
    (initial, initialReference, initialRelative, initialAbsolute)).2.2.2

/-- A step that keeps zero budgets zero, such as an exact maximum, keeps them zero through the
whole loop. -/
theorem foldBudgets_eq_zero (step : α → β → α) (reference : ℝ → β → ℝ)
    (relative absolute : α → ℝ → ℝ → ℝ → β → ℝ) (initial : α) (initialReference : ℝ)
    (input : List β) (hrelative : ∀ state realValue value, relative state realValue 0 0 value = 0)
    (habsolute : ∀ state realValue value, absolute state realValue 0 0 value = 0) :
    foldRelative step reference relative absolute initial initialReference 0 0 input = 0 ∧
      foldAbsolute step reference relative absolute initial initialReference 0 0 input = 0 := by
  have fixed := foldBudget_eq_of_fixed step reference (pairedBudget relative absolute) initial
    initialReference (0, 0) input fun state ref value =>
      Prod.ext (hrelative state ref value) (habsolute state ref value)
  exact ⟨congrArg Prod.fst fixed, congrArg Prod.snd fixed⟩

/-- Lift a mixed bound on one step through a list loop. The relation `invariant` between the
accumulator and its reference, such as finiteness or a sign, holds initially and is preserved at
each step together with the bound. -/
theorem fold_mixedError (observe : α → ℝ) (step : α → β → α) (reference : ℝ → β → ℝ)
    (relative absolute : α → ℝ → ℝ → ℝ → β → ℝ) (invariant : α → ℝ → Prop)
    (condition : α → ℝ → ℝ → ℝ → β → Prop) (initial : α)
    (initialReference initialRelative initialAbsolute : ℝ) (input : List β)
    (hinit : MixedError (observe initial) initialReference initialRelative initialAbsolute ∧
      invariant initial initialReference)
    (hstep : ∀ state realValue r a value, condition state realValue r a value →
      MixedError (observe state) realValue r a ∧ invariant state realValue →
      MixedError (observe (step state value)) (reference realValue value)
          (relative state realValue r a value) (absolute state realValue r a value) ∧
        invariant (step state value) (reference realValue value))
    (hvalid : AllSteps (mixedFoldStep step reference relative absolute)
      (fun state value => condition state.1 state.2.1 state.2.2.1 state.2.2.2 value)
      (initial, initialReference, initialRelative, initialAbsolute) input) :
    MixedError (observe (input.foldl step initial)) (input.foldl reference initialReference)
        (foldRelative step reference relative absolute initial initialReference initialRelative
          initialAbsolute input)
        (foldAbsolute step reference relative absolute initial initialReference initialRelative
          initialAbsolute input) ∧
      invariant (input.foldl step initial) (input.foldl reference initialReference) :=
  fold_relation step reference (pairedBudget relative absolute)
    (fun state ref budgets => MixedError (observe state) ref budgets.1 budgets.2 ∧
      invariant state ref) (fun state ref budgets => condition state ref budgets.1 budgets.2)
    initial initialReference (initialRelative, initialAbsolute) input hinit
    (fun state ref budgets => hstep state ref budgets.1 budgets.2) hvalid

end List
