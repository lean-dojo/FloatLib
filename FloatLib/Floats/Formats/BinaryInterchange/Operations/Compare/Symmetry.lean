/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Operations.Compare.Finite
public import FloatLib.Floats.Formats.BinaryInterchange.Operations.Compare.Zero
public import FloatLib.Floats.Formats.BinaryInterchange.Operations.TotalOrder.Semantics

import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Exact

/-!
# Comparison, minimum and maximum with the operands exchanged

What changes when the two operands of a comparison or of an extremum change places, for every
descriptor `fmt`, and which operand an extremum returns.

* `compare_swap`: the comparison is reversed, and unordered when it was.
* `eq_of_compare_eq_some_eq`: two words that compare equal are the same word, unless both are
  zeros. The two zeros of a format with a signed zero compare equal.
* `minimum_comm`, `maximum_comm`, `minimumNumber_comm`, `maximumNumber_comm`: the four extrema
  return the same word in either order, signed zeros included, unless both operands are NaNs.
  With two NaNs the left one is selected among two of one kind, and the two orders may differ.
* `minimum_eq_ite_totalOrder`, `maximum_eq_ite_totalOrder`: the minimum of two numbers is the
  one that `totalOrder` puts first, and the maximum is the other. `totalOrder` puts `-0` before
  `+0`, which is where it differs from `compare`. A format without a signed zero has one zero,
  which is both operands then.
* `isFinite_minimum`, `isFinite_minimumNumber`, `isFinite_maximumNumber`,
  `toReal_minimumNumber_eq_min_of_isFinite`, `toReal_maximumNumber_eq_max_of_isFinite`: on finite
  operands the extrema are finite, and the number extrema have the real `min` and `max` of the
  two values, as `minimum` and `maximum` do.
* `number?`: a word that is no NaN. `number?_minimumNumber` and `number?_maximumNumber` say that
  the two number extrema ignore a NaN operand and select by `totalOrder` otherwise.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

variable {fmt : FloatFormat}

/-! ## Comparison -/

/-- Exchanging the operands of the comparison of two numbers reverses its result. -/
theorem compareNonNaN_swap (x y : Model fmt) (hx : isNaN x = false) (hy : isNaN y = false) :
    (compareNonNaN x y hx hy).swap = compareNonNaN y x hy hx := by
  unfold compareNonNaN
  by_cases hix : isInfinite x = true <;> by_cases hiy : isInfinite y = true
  · simp only [hix, hiy, ↓reduceDIte, ↓reduceIte]
    cases hsx : signBit x <;> cases hsy : signBit y <;> rfl
  · simp only [hix, hiy, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
    cases hsx : signBit x <;> rfl
  · simp only [hix, hiy, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
    cases hsy : signBit y <;> rfl
  · simp only [hix, hiy, ↓reduceDIte, Bool.false_eq_true]
    exact cmpDyadic_swap _ _

/--
**Exchanging the operands reverses a comparison.** `compare y x` is `compare x y` with `.lt` and
`.gt` exchanged, and it is unordered exactly when `compare x y` is.
-/
theorem compare_swap (x y : Model fmt) : compare y x = (compare x y).map Ordering.swap := by
  cases hx : isNaN x <;> cases hy : isNaN y
  · rw [compare_eq_some_compareNonNaN x y hx hy, compare_eq_some_compareNonNaN y x hy hx,
      Option.map_some, compareNonNaN_swap]
  all_goals simp [compare, hx, hy]

/-- Two numbers that compare equal and are not both zeros are the same word. -/
theorem eq_of_compareNonNaN_eq (x y : Model fmt) (hx : isNaN x = false) (hy : isNaN y = false)
    (h : compareNonNaN x y hx hy = .eq) (hz : ¬(isZero x = true ∧ isZero y = true)) : x = y := by
  unfold compareNonNaN at h
  by_cases hix : isInfinite x = true <;> by_cases hiy : isInfinite y = true
  · simp only [hix, hiy, ↓reduceDIte, ↓reduceIte] at h
    apply eq_of_isInfinite hix hiy
    cases hsx : signBit x <;> cases hsy : signBit y <;> simp_all
  · simp only [hix, hiy, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true] at h
    cases hsx : signBit x <;> simp_all
  · simp only [hix, hiy, ↓reduceDIte, Bool.false_eq_true] at h
    cases hsy : signBit y <;> simp_all
  · simp only [hix, hiy, ↓reduceDIte, Bool.false_eq_true] at h
    have hfx := isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false x hx (by simpa using hix)
    have hfy := isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false y hy (by simpa using hiy)
    obtain ⟨dx, hdx⟩ := exists_toDyadic?_of_isFinite hfx
    obtain ⟨dy, hdy⟩ := exists_toDyadic?_of_isFinite hfy
    rw [finiteDyadic_eq_of_toDyadic _ hdx, finiteDyadic_eq_of_toDyadic _ hdy, cmpDyadic_eq_iff] at h
    have hrx : toReal x = dx.toReal := by simp [toReal, toReal?, hdx]
    have hry : toReal y = dy.toReal := by simp [toReal, toReal?, hdy]
    cases hzx : isZero x
    · have hne : dx.toReal ≠ 0 := by
        rw [Ne, Dyadic.toReal_eq_zero_iff]
        exact significand_ne_zero_of_toDyadic?_some_of_isZero_eq_false hdx hzx
      exact eq_of_toReal_eq_of_nonzero (by rw [hrx, hry, h]) (by rw [hrx]; exact hne)
    · exfalso
      apply hz
      refine ⟨hzx, ?_⟩
      have hdx0 := toDyadic?_eq_zero_of_isZero_eq_true x hzx
      rw [hdx] at hdx0
      have hsig : dx.significand = 0 := by cases hdx0; rfl
      have h0 : dy.toReal = 0 := by rw [← h, Dyadic.toReal_eq_zero_iff]; exact hsig
      exact isZero_eq_true_of_toDyadic?_some_of_mant_eq_zero hdy
        ((Dyadic.toReal_eq_zero_iff dy).mp h0)

/--
**Equal comparison is equality of words, except between zeros.** If `compare x y = some .eq` and
`x` and `y` are not both zeros, then `x = y`. The two zeros of a format with a signed zero compare
equal and differ.
-/
theorem eq_of_compare_eq_some_eq {x y : Model fmt} (h : compare x y = some .eq)
    (hz : ¬(isZero x = true ∧ isZero y = true)) : x = y := by
  have hx : isNaN x = false := by
    cases hx : isNaN x
    · rfl
    · simp [(compare_eq_none_iff x y).2 (.inl hx)] at h
  have hy : isNaN y = false := by
    cases hy : isNaN y
    · rfl
    · simp [(compare_eq_none_iff x y).2 (.inr hy)] at h
  exact eq_of_compareNonNaN_eq x y hx hy (compareNonNaN_eq_of_compare_eq_some x y hx hy h) hz

/-! ## Minimum and maximum -/

/-- The two kernels of `minimum` and `maximum` on two numbers, in either order. -/
private theorem value_minimum_maximum_comm (x y : Model fmt) (hx : isNaN x = false)
    (hy : isNaN y = false) :
    Internal.Value.minimum x y = Internal.Value.minimum y x ∧
      Internal.Value.maximum x y = Internal.Value.maximum y x := by
  have hn1 : chooseNaN2 x y = none := (chooseNaN2_eq_none_iff x y).2 ⟨hx, hy⟩
  have hn2 : chooseNaN2 y x = none := (chooseNaN2_eq_none_iff y x).2 ⟨hy, hx⟩
  unfold Internal.Value.minimum Internal.Value.maximum withNaNSelection
  simp only [hn1, hn2, ↓reduceDIte]
  rw [← compareNonNaN_swap x y hx hy]
  cases hc : compareNonNaN x y hx hy
  · exact ⟨rfl, rfl⟩
  · by_cases hz : isZero x = true ∧ isZero y = true
    · simp [hz.1, hz.2, Bool.or_comm, Bool.and_comm]
    · have := eq_of_compareNonNaN_eq x y hx hy hc hz
      subst this
      exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- With exactly one NaN operand, both orders of an extremum return that NaN, quieted. -/
private theorem value_extremum_of_one_isNaN (x y : Model fmt)
    (h : ¬(isNaN x = true ∧ isNaN y = true)) (hsome : isNaN x = true ∨ isNaN y = true) :
    Internal.Value.minimum x y = Internal.Value.minimum y x ∧
      Internal.Value.maximum x y = Internal.Value.maximum y x := by
  obtain ⟨nan, hnan⟩ := Option.isSome_iff_exists.1 ((chooseNaN2_isSome_iff x y).2 hsome)
  have hswap : chooseNaN2 y x = some nan := by
    rw [chooseNaN2_comm y x fun ⟨hy, hx⟩ => h ⟨hx, hy⟩, hnan]
  unfold Internal.Value.minimum Internal.Value.maximum
  rw [withNaNSelection_of_some _ _ nan hnan, withNaNSelection_of_some _ _ nan hswap,
    withNaNSelection_of_some _ _ nan hnan, withNaNSelection_of_some _ _ nan hswap]
  exact ⟨rfl, rfl⟩

/-- Both extrema in either order, unless both operands are NaNs. -/
private theorem value_extrema_comm (x y : Model fmt) (h : ¬(isNaN x = true ∧ isNaN y = true)) :
    Internal.Value.minimum x y = Internal.Value.minimum y x ∧
      Internal.Value.maximum x y = Internal.Value.maximum y x := by
  cases hx : isNaN x <;> cases hy : isNaN y
  · exact value_minimum_maximum_comm x y hx hy
  · exact value_extremum_of_one_isNaN x y h (.inr hy)
  · exact value_extremum_of_one_isNaN x y h (.inl hx)
  · exact absurd ⟨hx, hy⟩ h

/--
**IEEE `minimum` commutes.** `minimum x y` and `minimum y x` are the same word, also for two
zeros of different signs and when one operand is a NaN, unless both operands are NaNs.
-/
theorem minimum_comm (x y : Model fmt) (h : ¬(isNaN x = true ∧ isNaN y = true)) :
    minimum x y = minimum y x :=
  (value_extrema_comm x y h).1

/-- **IEEE `maximum` commutes**, bit for bit, unless both operands are NaNs. -/
theorem maximum_comm (x y : Model fmt) (h : ¬(isNaN x = true ∧ isNaN y = true)) :
    maximum x y = maximum y x :=
  (value_extrema_comm x y h).2

/-- **`minimumNumber` commutes**, bit for bit, unless both operands are NaNs. -/
theorem minimumNumber_comm (x y : Model fmt) (h : ¬(isNaN x = true ∧ isNaN y = true)) :
    minimumNumber x y = minimumNumber y x := by
  cases hx : isNaN x <;> cases hy : isNaN y
  · rw [minimumNumber_eq_minimum_of_not_isNaN x y hx hy,
      minimumNumber_eq_minimum_of_not_isNaN y x hy hx, minimum_comm x y h]
  · rw [minimumNumber_of_isNaN_right x y hx hy, minimumNumber_of_isNaN_left y x hy hx]
  · rw [minimumNumber_of_isNaN_left x y hx hy, minimumNumber_of_isNaN_right y x hy hx]
  · exact absurd ⟨hx, hy⟩ h

/-- **`maximumNumber` commutes**, bit for bit, unless both operands are NaNs. -/
theorem maximumNumber_comm (x y : Model fmt) (h : ¬(isNaN x = true ∧ isNaN y = true)) :
    maximumNumber x y = maximumNumber y x := by
  cases hx : isNaN x <;> cases hy : isNaN y
  · rw [maximumNumber_eq_maximum_of_not_isNaN x y hx hy,
      maximumNumber_eq_maximum_of_not_isNaN y x hy hx, maximum_comm x y h]
  · rw [maximumNumber_of_isNaN_right x y hx hy, maximumNumber_of_isNaN_left y x hy hx]
  · rw [maximumNumber_of_isNaN_left x y hx hy, maximumNumber_of_isNaN_right y x hy hx]
  · exact absurd ⟨hx, hy⟩ h

/-! ## Selection by the total order -/

/-- Both extrema of two numbers as selections by `totalOrder`. -/
private theorem value_extrema_eq_ite_totalOrder (x y : Model fmt) (hx : isNaN x = false)
    (hy : isNaN y = false) :
    Internal.Value.minimum x y = (if totalOrder x y then x else y) ∧
      Internal.Value.maximum x y = (if totalOrder x y then y else x) := by
  have hn : chooseNaN2 x y = none := (chooseNaN2_eq_none_iff x y).2 ⟨hx, hy⟩
  have hc : compare x y = some (compareNonNaN x y hx hy) := by simp [compare, hx, hy]
  unfold Internal.Value.minimum Internal.Value.maximum withNaNSelection
  simp only [hn, ↓reduceDIte]
  cases h : compareNonNaN x y hx hy
  · rw [h] at hc
    simp [totalOrder_of_compare_eq_lt hc]
  · by_cases hz : isZero x = true ∧ isZero y = true
    · obtain ⟨hzx, hzy⟩ := hz
      have ex : ∀ s, signBit x = s → zero fmt s = x := fun s hs => by
        rw [← hs]
        exact (eq_zero_of_isZero hzx).symm
      have ey : ∀ s, signBit y = s → zero fmt s = y := fun s hs => by
        rw [← hs]
        exact (eq_zero_of_isZero hzy).symm
      simp only [hzx, hzy, Bool.and_self, ↓reduceIte, totalOrder_zero_iff hzx hzy]
      cases hsx : signBit x <;> cases hsy : signBit y <;>
        simp only [Bool.or_false, Bool.or_true, Bool.and_false, Bool.and_true, Bool.not_false,
          Bool.not_true, ↓reduceIte, Bool.false_eq_true] <;>
        first
        | exact ⟨ex _ hsx, ey _ hsy⟩
        | exact ⟨ey _ hsy, ex _ hsx⟩
    · have := eq_of_compareNonNaN_eq x y hx hy h hz
      subst this
      have hzx : isZero x = false := by cases h' : isZero x <;> simp_all
      simp [hzx]
  · rw [h] at hc
    simp [totalOrder_eq_false_of_compare_eq_gt hc]

/--
**The minimum of two numbers is the one the total order puts first.** For `x` and `y` that are
not NaNs, `minimum x y` is `x` when `totalOrder x y` and `y` otherwise, in every format.
`totalOrder` puts `-0` before `+0`, as `minimum` does.
-/
theorem minimum_eq_ite_totalOrder (x y : Model fmt) (hx : isNaN x = false)
    (hy : isNaN y = false) : minimum x y = if totalOrder x y then x else y :=
  (value_extrema_eq_ite_totalOrder x y hx hy).1

/-- **The maximum of two numbers is the one the total order puts last**: `maximum x y` is `y`
when `totalOrder x y` and `x` otherwise, in every format. -/
theorem maximum_eq_ite_totalOrder (x y : Model fmt) (hx : isNaN x = false)
    (hy : isNaN y = false) : maximum x y = if totalOrder x y then y else x :=
  (value_extrema_eq_ite_totalOrder x y hx hy).2

/-! ## Finite operands -/

/-- The `minimum` of two finite values is finite, in every format. -/
theorem isFinite_minimum (x y : Model fmt) (hx : isFinite x = true) (hy : isFinite y = true) :
    isFinite (minimum x y) = true := by
  rw [minimum_eq_ite_totalOrder x y (isNaN_eq_false_of_isFinite_eq_true x hx)
    (isNaN_eq_false_of_isFinite_eq_true y hy)]
  split <;> assumption

/-- `minimumNumber` of two finite values is finite, in every format. -/
theorem isFinite_minimumNumber (x y : Model fmt) (hx : isFinite x = true)
    (hy : isFinite y = true) : isFinite (minimumNumber x y) = true := by
  rw [minimumNumber_eq_minimum_of_not_isNaN x y (isNaN_eq_false_of_isFinite_eq_true x hx)
    (isNaN_eq_false_of_isFinite_eq_true y hy)]
  exact isFinite_minimum x y hx hy

/-- `maximumNumber` of two finite values is finite, in every format. -/
theorem isFinite_maximumNumber (x y : Model fmt) (hx : isFinite x = true)
    (hy : isFinite y = true) : isFinite (maximumNumber x y) = true := by
  rw [maximumNumber_eq_maximum_of_not_isNaN x y (isNaN_eq_false_of_isFinite_eq_true x hx)
    (isNaN_eq_false_of_isFinite_eq_true y hy)]
  exact isFinite_maximum x y hx hy

/-- On finite operands, `minimumNumber` has the smaller of the two real values. -/
theorem toReal_minimumNumber_eq_min_of_isFinite (x y : Model fmt) (hx : isFinite x = true)
    (hy : isFinite y = true) : toReal (minimumNumber x y) = min (toReal x) (toReal y) := by
  rw [minimumNumber_eq_minimum_of_not_isNaN x y (isNaN_eq_false_of_isFinite_eq_true x hx)
    (isNaN_eq_false_of_isFinite_eq_true y hy)]
  exact toReal_minimum_eq_min_of_isFinite x y hx hy

/-- On finite operands, `maximumNumber` has the larger of the two real values. -/
theorem toReal_maximumNumber_eq_max_of_isFinite (x y : Model fmt) (hx : isFinite x = true)
    (hy : isFinite y = true) : toReal (maximumNumber x y) = max (toReal x) (toReal y) := by
  rw [maximumNumber_eq_maximum_of_not_isNaN x y (isNaN_eq_false_of_isFinite_eq_true x hx)
    (isNaN_eq_false_of_isFinite_eq_true y hy)]
  exact toReal_maximum_eq_max_of_isFinite x y hx hy

/-! ## Words that are numbers -/

/-- The word `x` when it is a number, and `none` for every NaN, whatever its sign and payload. -/
def number? (x : Model fmt) : Option (Model fmt) :=
  if isNaN x then none else some x

/-- A NaN is no number. -/
@[simp] theorem number?_of_isNaN {x : Model fmt} (hx : isNaN x = true) : number? x = none := by
  simp [number?, hx]

/-- A word that is no NaN is itself as a number. -/
@[simp] theorem number?_of_isNaN_eq_false {x : Model fmt} (hx : isNaN x = false) :
    number? x = some x := by
  simp [number?, hx]

/--
**`minimumNumber` selects among the numbers by the total order.** As a number, `minimumNumber x y`
is the merge of `x` and `y` as numbers: the one that `totalOrder` puts first when both are
numbers, the number when one operand is a NaN, and no number when both are.
-/
theorem number?_minimumNumber (x y : Model fmt) :
    number? (minimumNumber x y) =
      Option.merge (fun a b => if totalOrder a b then a else b) (number? x) (number? y) := by
  cases hx : isNaN x <;> cases hy : isNaN y
  · rw [minimumNumber_eq_minimum_of_not_isNaN x y hx hy, minimum_eq_ite_totalOrder x y hx hy,
      number?_of_isNaN_eq_false hx, number?_of_isNaN_eq_false hy, Option.merge_some_some]
    split <;> simp [hx, hy]
  · rw [minimumNumber_of_isNaN_right x y hx hy]
    simp [hx, hy]
  · rw [minimumNumber_of_isNaN_left x y hx hy]
    simp [hx, hy]
  · rw [minimumNumber_of_isNaN_both x y hx hy]
    simp [hx, hy, isNaN_bothNaNNumber hx hy]

/--
**`maximumNumber` selects among the numbers by the total order.** As a number, `maximumNumber x y`
is the one that `totalOrder` puts last when both operands are numbers, the number when one is a
NaN, and no number when both are.
-/
theorem number?_maximumNumber (x y : Model fmt) :
    number? (maximumNumber x y) =
      Option.merge (fun a b => if totalOrder b a then a else b) (number? x) (number? y) := by
  cases hx : isNaN x <;> cases hy : isNaN y
  · rw [maximumNumber_eq_maximum_of_not_isNaN x y hx hy, maximum_comm x y (by simp [hx]),
      maximum_eq_ite_totalOrder y x hy hx, number?_of_isNaN_eq_false hx,
      number?_of_isNaN_eq_false hy, Option.merge_some_some]
    split <;> simp [hx, hy]
  · rw [maximumNumber_of_isNaN_right x y hx hy]
    simp [hx, hy]
  · rw [maximumNumber_of_isNaN_left x y hx hy]
    simp [hx, hy]
  · rw [maximumNumber_of_isNaN_both x y hx hy]
    simp [hx, hy, isNaN_bothNaNNumber hx hy]

end Model
end FloatLib.Floats.Formats.BinaryInterchange
