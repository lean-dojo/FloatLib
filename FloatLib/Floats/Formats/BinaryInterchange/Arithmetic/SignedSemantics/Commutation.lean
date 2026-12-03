/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Finite
public import FloatLib.Floats.Formats.BinaryInterchange.Operations.TotalOrder.Encoding

import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Proof
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Core

/-!
# Addition and multiplication commute on words, and a NaN operand gives a NaN

For every descriptor `fmt` and every rounding direction:

* `add_comm_of_not_isNaN`, `mul_comm_of_not_isNaN`: `x + y` and `y + x` are the same word, and so
  are `x * y` and `y * x`, signed zeros and infinities included, unless both operands are NaNs.
  With two NaNs the left one is selected among two of one kind, so the two orders may differ in
  the payload.
* `isNaN_add_of_isNaN`, `isNaN_sub_of_isNaN`, `isNaN_mul_of_isNaN`, `isNaN_div_of_isNaN`: an
  operation with a NaN operand returns a NaN.

Subtraction and division do not commute, and the fused multiply-add commutes in its two factors
by the same argument as the product.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

variable {fmt : FloatFormat}

/-! ## A NaN operand -/

/-- The selected NaN is the result of an addition, in every direction. -/
private theorem add_of_chooseNaN2 (mode : IEEERoundingMode) {x y nan : Model fmt}
    (hnan : chooseNaN2 x y = some nan) : add x y (mode := mode) = nan := by
  cases mode
  · rw [Proof.add_eq_spec]
    unfold Spec.add
    rw [hnan]
    have hfinite : ¬(isFinite x = true ∧ isFinite y = true) := fun ⟨hx, hy⟩ => by
      simp [chooseNaN2_none_of_isFinite x y hx hy] at hnan
    cases hdx : toDyadic? x <;> cases hdy : toDyadic? y <;> try rfl
    exact absurd ⟨isFinite_eq_true_of_toDyadic?_some hdx, isFinite_eq_true_of_toDyadic?_some hdy⟩
      hfinite
  all_goals
    simp only [add, Internal.Directed.add]
    exact withNaNSelection_of_some _ _ nan hnan

/-- The selected NaN is the result of a multiplication, in every direction. -/
private theorem mul_of_chooseNaN2 (mode : IEEERoundingMode) {x y nan : Model fmt}
    (hnan : chooseNaN2 x y = some nan) : mul x y (mode := mode) = nan := by
  cases mode
  · rw [Proof.mul_eq_spec]
    unfold Spec.mul
    rw [hnan]
    have hfinite : ¬(isFinite x = true ∧ isFinite y = true) := fun ⟨hx, hy⟩ => by
      simp [chooseNaN2_none_of_isFinite x y hx hy] at hnan
    cases hdx : toDyadic? x <;> cases hdy : toDyadic? y <;> try rfl
    exact absurd ⟨isFinite_eq_true_of_toDyadic?_some hdx, isFinite_eq_true_of_toDyadic?_some hdy⟩
      hfinite
  all_goals
    simp only [mul, Internal.Directed.mul]
    exact withNaNSelection_of_some _ _ nan hnan

/--
**A sum with a NaN operand is a NaN**, in every format and rounding direction.
-/
theorem isNaN_add_of_isNaN {x y : Model fmt} (h : isNaN x = true ∨ isNaN y = true)
    (mode : IEEERoundingMode := .nearest) : isNaN (add x y (mode := mode)) = true := by
  obtain ⟨nan, hnan⟩ := Option.isSome_iff_exists.1 ((chooseNaN2_isSome_iff x y).2 h)
  rw [add_of_chooseNaN2 mode hnan]
  exact isNaN_of_chooseNaN2_eq_some hnan

/-- **A product with a NaN operand is a NaN**, in every format and rounding direction. -/
theorem isNaN_mul_of_isNaN {x y : Model fmt} (h : isNaN x = true ∨ isNaN y = true)
    (mode : IEEERoundingMode := .nearest) : isNaN (mul x y (mode := mode)) = true := by
  obtain ⟨nan, hnan⟩ := Option.isSome_iff_exists.1 ((chooseNaN2_isSome_iff x y).2 h)
  rw [mul_of_chooseNaN2 mode hnan]
  exact isNaN_of_chooseNaN2_eq_some hnan

/-- **A difference with a NaN operand is a NaN**, in every format and rounding direction. -/
theorem isNaN_sub_of_isNaN {x y : Model fmt} (h : isNaN x = true ∨ isNaN y = true)
    (mode : IEEERoundingMode := .nearest) : isNaN (sub x y (mode := mode)) = true := by
  have hsub : sub x y (mode := mode) = add x (neg y) (mode := mode) := by
    rw [← Internal.Directed.sub_eq, ← Internal.Directed.add_eq]
    rfl
  rw [hsub]
  exact isNaN_add_of_isNaN (h.imp_right fun hy => (isNaN_neg y).trans hy) mode

/-- The selected NaN is the result of a division, in every direction. -/
private theorem div_of_chooseNaN2 (mode : IEEERoundingMode) {x y nan : Model fmt}
    (hnan : chooseNaN2 x y = some nan) : div x y (mode := mode) = nan := by
  cases mode
  · rw [Proof.div_eq_spec]
    unfold Spec.div
    have hfinite : ¬(isFinite x = true ∧ isFinite y = true) := fun ⟨hx, hy⟩ => by
      simp [chooseNaN2_none_of_isFinite x y hx hy] at hnan
    cases hdx : toDyadic? x <;> cases hdy : toDyadic? y
    case some.some dx dy =>
      exact absurd
        ⟨isFinite_eq_true_of_toDyadic?_some hdx, isFinite_eq_true_of_toDyadic?_some hdy⟩ hfinite
    all_goals simp [Spec.divSpecial, hnan]
  all_goals
    simp only [div, Internal.Directed.div]
    exact withNaNSelection_of_some _ _ nan hnan

/-- **A quotient with a NaN operand is a NaN**, in every format and rounding direction. -/
theorem isNaN_div_of_isNaN {x y : Model fmt} (h : isNaN x = true ∨ isNaN y = true)
    (mode : IEEERoundingMode := .nearest) : isNaN (div x y (mode := mode)) = true := by
  obtain ⟨nan, hnan⟩ := Option.isSome_iff_exists.1 ((chooseNaN2_isSome_iff x y).2 h)
  rw [div_of_chooseNaN2 mode hnan]
  exact isNaN_of_chooseNaN2_eq_some hnan

/-! ## Addition -/

/-- The zero of an exact zero sum does not depend on the order of the two signs. -/
private theorem zeroForExactSum_comm (mode : IEEERoundingMode) (left right : Bool) :
    zeroForExactSum fmt mode left right = zeroForExactSum fmt mode right left := by
  cases mode <;> cases left <;> cases right <;> rfl

/-- Addition of two numbers in either order, in a direction other than to nearest even. -/
private theorem directed_add_comm (mode : IEEERoundingMode) (hmode : mode ≠ .nearest)
    (x y : Model fmt) (hx : isNaN x = false) (hy : isNaN y = false) :
    add x y (mode := mode) = add y x (mode := mode) := by
  have hxy : chooseNaN2 x y = none := (chooseNaN2_eq_none_iff x y).2 ⟨hx, hy⟩
  have hyx : chooseNaN2 y x = none := (chooseNaN2_eq_none_iff y x).2 ⟨hy, hx⟩
  cases hix : isInfinite x <;> cases hiy : isInfinite y
  · obtain ⟨dx, hdx⟩ := exists_toDyadic?_of_isFinite
      (isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false x hx hix)
    obtain ⟨dy, hdy⟩ := exists_toDyadic?_of_isFinite
      (isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false y hy hiy)
    rw [add_eq_of_toDyadic?_some mode hmode hdx hdy, add_eq_of_toDyadic?_some mode hmode hdy hdx,
      show addDyadic dy dx = addDyadic dx dy from Numerics.Dyadic.add_comm dy dx,
      zeroForExactSum_comm mode dy.negative dx.negative]
  · cases mode <;> first
      | exact absurd rfl hmode
      | simp [add, Internal.Directed.add, hxy, hyx, hix, hiy]
  · cases mode <;> first
      | exact absurd rfl hmode
      | simp [add, Internal.Directed.add, hxy, hyx, hix, hiy]
  · by_cases hs : signBit x = signBit y
    · rw [eq_of_isInfinite hix hiy hs]
    · cases mode <;> first
        | exact absurd rfl hmode
        | simp [add, Internal.Directed.add, hxy, hyx, hix, hiy, hs, Ne.symm hs]

/--
**Addition commutes on words.** In every format and rounding direction, `x + y` and `y + x` are
the same word, also for zeros of different signs and for infinities, unless both operands are
NaNs.
-/
theorem add_comm_of_not_isNaN (x y : Model fmt) (h : ¬(isNaN x = true ∧ isNaN y = true))
    (mode : IEEERoundingMode := .nearest) : add x y (mode := mode) = add y x (mode := mode) := by
  cases hx : isNaN x <;> cases hy : isNaN y
  · by_cases hmode : mode = .nearest
    · subst hmode
      rw [Proof.add_eq_spec, Proof.add_eq_spec]
      unfold Spec.add
      rw [(chooseNaN2_eq_none_iff x y).2 ⟨hx, hy⟩, (chooseNaN2_eq_none_iff y x).2 ⟨hy, hx⟩]
      cases hdx : toDyadic? x <;> cases hdy : toDyadic? y
      all_goals simp only
      case some.some dx dy => simp [addDyadic, Numerics.Dyadic.add_comm]
      all_goals
        cases hix : isInfinite x <;> cases hiy : isInfinite y <;> simp
        by_cases hs : signBit x = signBit y
        · simp [eq_of_isInfinite hix hiy hs]
        · simp [hs, Ne.symm hs]
    · exact directed_add_comm mode hmode x y hx hy
  · obtain ⟨nan, hnan⟩ := Option.isSome_iff_exists.1 ((chooseNaN2_isSome_iff x y).2 (.inr hy))
    rw [add_of_chooseNaN2 mode hnan, add_of_chooseNaN2 mode
      ((chooseNaN2_comm y x fun ⟨hy', hx'⟩ => h ⟨hx', hy'⟩).trans hnan)]
  · obtain ⟨nan, hnan⟩ := Option.isSome_iff_exists.1 ((chooseNaN2_isSome_iff x y).2 (.inl hx))
    rw [add_of_chooseNaN2 mode hnan, add_of_chooseNaN2 mode
      ((chooseNaN2_comm y x fun ⟨hy', hx'⟩ => h ⟨hx', hy'⟩).trans hnan)]
  · exact absurd ⟨hx, hy⟩ h

/-! ## Multiplication -/

/-- Multiplication of two numbers in either order, in a direction other than to nearest even. -/
private theorem directed_mul_comm (mode : IEEERoundingMode) (hmode : mode ≠ .nearest)
    (x y : Model fmt) (hx : isNaN x = false) (hy : isNaN y = false) :
    mul x y (mode := mode) = mul y x (mode := mode) := by
  have hxy : chooseNaN2 x y = none := (chooseNaN2_eq_none_iff x y).2 ⟨hx, hy⟩
  have hyx : chooseNaN2 y x = none := (chooseNaN2_eq_none_iff y x).2 ⟨hy, hx⟩
  cases hix : isInfinite x <;> cases hiy : isInfinite y
  · obtain ⟨dx, hdx⟩ := exists_toDyadic?_of_isFinite
      (isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false x hx hix)
    obtain ⟨dy, hdy⟩ := exists_toDyadic?_of_isFinite
      (isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false y hy hiy)
    rw [mul_eq_of_toDyadic?_some mode hmode hdx hdy, mul_eq_of_toDyadic?_some mode hmode hdy hdx,
      Bool.xor_comm dy.negative, Nat.mul_comm dy.significand, Int.add_comm dy.exponent]
  all_goals
    cases mode <;> first
      | exact absurd rfl hmode
      | simp [mul, Internal.Directed.mul, withNaNSelection_of_none _ _ hxy,
          withNaNSelection_of_none _ _ hyx, hix, hiy, bne_comm,
          isZero_eq_false_of_isInfinite_eq_true x, isZero_eq_false_of_isInfinite_eq_true y]

/--
**Multiplication commutes on words.** In every format and rounding direction, `x * y` and `y * x`
are the same word, unless both operands are NaNs.
-/
theorem mul_comm_of_not_isNaN (x y : Model fmt) (h : ¬(isNaN x = true ∧ isNaN y = true))
    (mode : IEEERoundingMode := .nearest) : mul x y (mode := mode) = mul y x (mode := mode) := by
  cases hx : isNaN x <;> cases hy : isNaN y
  · by_cases hmode : mode = .nearest
    · subst hmode
      rw [Proof.mul_eq_spec, Proof.mul_eq_spec]
      unfold Spec.mul
      rw [(chooseNaN2_eq_none_iff x y).2 ⟨hx, hy⟩, (chooseNaN2_eq_none_iff y x).2 ⟨hy, hx⟩]
      cases hdx : toDyadic? x <;> cases hdy : toDyadic? y
      all_goals simp only
      case some.some dx dy => simp [Bool.xor_comm, Bool.or_comm, Nat.mul_comm, Int.add_comm]
      all_goals
        cases hix : isInfinite x <;> cases hiy : isInfinite y <;> simp [bne_comm]
        simp [isZero_eq_false_of_isInfinite_eq_true x hix,
          isZero_eq_false_of_isInfinite_eq_true y hiy]
    · exact directed_mul_comm mode hmode x y hx hy
  · obtain ⟨nan, hnan⟩ := Option.isSome_iff_exists.1 ((chooseNaN2_isSome_iff x y).2 (.inr hy))
    rw [mul_of_chooseNaN2 mode hnan, mul_of_chooseNaN2 mode
      ((chooseNaN2_comm y x fun ⟨hy', hx'⟩ => h ⟨hx', hy'⟩).trans hnan)]
  · obtain ⟨nan, hnan⟩ := Option.isSome_iff_exists.1 ((chooseNaN2_isSome_iff x y).2 (.inl hx))
    rw [mul_of_chooseNaN2 mode hnan, mul_of_chooseNaN2 mode
      ((chooseNaN2_comm y x fun ⟨hy', hx'⟩ => h ⟨hx', hy'⟩).trans hnan)]
  · exact absurd ⟨hx, hy⟩ h

end Model
end FloatLib.Floats.Formats.BinaryInterchange
