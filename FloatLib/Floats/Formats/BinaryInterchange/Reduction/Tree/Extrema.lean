/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Operations.Compare.Symmetry
public import FloatLib.Numerics.Reduction.Tree

/-!
# Reductions by the number extrema

`minimumNumber` and `maximumNumber` commute bit for bit unless both operands are NaNs, and then
the selected NaN can depend on the order. So the word that a reduction by one of them
returns can depend on the schedule, but only in which NaN it is. Read as a number, with every
NaN identified (`number?`), the result is the same for every schedule over the same inputs, in
every format:

* `ReductionTree.number?_eval_minimumNumber_of_perm`,
  `ReductionTree.number?_eval_maximumNumber_of_perm`: two schedules whose inputs are a
  permutation of each other give the same number, or both give a NaN.

They are instances of `Numerics.ReductionTree.apply_eval_eq_of_perm`: as numbers the two extrema
merge their operands by the first, or the last, in `totalOrder` (`number?_minimumNumber`,
`number?_maximumNumber`), and selecting by a total order is commutative and associative.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model

variable {fmt : FloatFormat} {α : Type*}

/-- Selecting the first of two elements in a total order, given as a Boolean relation, is
commutative and associative. -/
private theorem select_commutative_associative {β : Type*} (le : β → β → Bool)
    (total : ∀ a b, le a b = true ∨ le b a = true)
    (trans : ∀ {a b c}, le a b = true → le b c = true → le a c = true)
    (antisymm : ∀ {a b}, le a b = true → le b a = true → a = b) :
    Std.Commutative (fun a b => if le a b then a else b) ∧
      Std.Associative (fun a b => if le a b then a else b) := by
  refine ⟨⟨fun a b => ?_⟩, ⟨fun a b c => ?_⟩⟩
  · by_cases hab : le a b = true <;> by_cases hba : le b a = true
    · simpa [hab, hba] using antisymm hab hba
    · simp [hab, hba]
    · simp [hab, hba]
    · exact absurd (total a b) (by simp [hab, hba])
  · by_cases hab : le a b = true <;> by_cases hbc : le b c = true
    · simp [hab, hbc, trans hab hbc]
    · simp [hab, hbc]
    · simp [hab, hbc]
    · have hca : le a c = false := by
        by_contra hac
        have hcb := (total b c).resolve_left hbc
        exact hab (trans (by simpa using hac) hcb)
      simp [hab, hbc, hca]

namespace ReductionTree

/--
As a number, a reduction by `minimumNumber` does not depend on the schedule: two schedules whose
inputs are a permutation of each other return the same number, or both return a NaN. The words
can differ only when both results are NaNs.
-/
theorem number?_eval_minimumNumber_of_perm {a b : Numerics.ReductionTree α}
    (h : a.leaves.Perm b.leaves) (value : α → Model fmt) :
    number? (a.eval (fun x y => minimumNumber x y) value) =
      number? (b.eval (fun x y => minimumNumber x y) value) := by
  obtain ⟨_, _⟩ := select_commutative_associative (totalOrder (fmt := fmt)) totalOrder_total
    totalOrder_trans totalOrder_antisymm
  exact Numerics.ReductionTree.apply_eval_eq_of_perm _ number? _ value
    (.of_forall _ _ _ number?_minimumNumber) (.of_forall _ _ _ number?_minimumNumber) h

/--
As a number, a reduction by `maximumNumber` does not depend on the schedule: two schedules whose
inputs are a permutation of each other return the same number, or both return a NaN.
-/
theorem number?_eval_maximumNumber_of_perm {a b : Numerics.ReductionTree α}
    (h : a.leaves.Perm b.leaves) (value : α → Model fmt) :
    number? (a.eval (fun x y => maximumNumber x y) value) =
      number? (b.eval (fun x y => maximumNumber x y) value) := by
  obtain ⟨_, _⟩ := select_commutative_associative (fun x y : Model fmt => totalOrder y x)
    (fun x y => totalOrder_total y x) (fun hxy hyz => totalOrder_trans hyz hxy)
    (fun hxy hyx => totalOrder_antisymm hyx hxy)
  exact Numerics.ReductionTree.apply_eval_eq_of_perm _ number? _ value
    (.of_forall _ _ _ number?_maximumNumber) (.of_forall _ _ _ number?_maximumNumber) h

end ReductionTree
end FloatLib.Floats.Formats.BinaryInterchange.Model
