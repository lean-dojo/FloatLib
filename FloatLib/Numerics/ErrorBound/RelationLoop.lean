/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.ErrorBound.Loop

/-!
# Equations for list-fold budgets

`List.foldBudget` returns its initial budget on the empty list. On a nonempty list it takes
one step in the computed state, reference state and budget, then folds over the tail.
-/

@[expose] public section

namespace List

variable {α β ρ κ : Type*}

/-- The budgets of an empty traversal are the budgets it starts with. -/
@[simp]
theorem foldBudget_nil (step : α → β → α) (reference : ρ → β → ρ)
    (budget : α → ρ → κ → β → κ) (initial : α) (shadow : ρ) (budgets : κ) :
    foldBudget step reference budget initial shadow budgets [] = budgets :=
  rfl

/-- The budgets of a traversal are those of its tail after the first step. -/
@[simp]
theorem foldBudget_cons (step : α → β → α) (reference : ρ → β → ρ)
    (budget : α → ρ → κ → β → κ) (initial : α) (shadow : ρ) (budgets : κ) (value : β)
    (rest : List β) :
    foldBudget step reference budget initial shadow budgets (value :: rest) =
      foldBudget step reference budget (step initial value) (reference shadow value)
        (budget initial shadow budgets value) rest :=
  rfl

end List
