/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import Mathlib.Data.Nat.Bitwise -- shake: keep (public reexport)
public import Mathlib.Data.Nat.Log -- shake: keep (public reexport)
public import Mathlib.Data.Nat.Sqrt

/-!
# Natural-number bit lemmas

These are small facts about reading natural numbers as bit strings, with no format involved.
Floating-point and posit proofs share them without depending on one another's representation layers.
-/

@[expose] public section

namespace Nat

/--
A value that fits in a given bit width also fits in every larger bit width.
-/
theorem lt_two_pow_of_lt_two_pow_of_le {value smallWidth largeWidth : Nat}
    (hvalue : value < 2 ^ smallWidth) (hwidth : smallWidth ≤ largeWidth) :
    value < 2 ^ largeWidth :=
  lt_of_lt_of_le hvalue (Nat.pow_le_pow_right (by decide) hwidth)

/--
For a value that fits in `width + 1` bits, bit `width` is set exactly when the value reaches
`2 ^ width`.
-/
theorem testBit_eq_true_iff_two_pow_le_of_lt {value width : Nat}
    (hvalue : value < 2 ^ (width + 1)) :
    value.testBit width = true ↔ 2 ^ width ≤ value :=
  ⟨Nat.ge_two_pow_of_testBit, fun hlower =>
    Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hlower hvalue⟩

/-- Left shifting a nonzero natural increases its binary logarithm by the shift distance. -/
theorem log2_shiftLeft_of_ne_zero (value shift : Nat) (hvalue : value ≠ 0) :
    (value <<< shift).log2 = value.log2 + shift := by
  simp only [Nat.shiftLeft_eq]
  induction shift with
  | zero => simp
  | succ shift ih =>
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm (value * 2 ^ shift) 2]
      rw [Nat.log2_two_mul]
      · rw [ih]
        omega
      · exact Nat.mul_ne_zero hvalue (pow_ne_zero _ (by decide))

/-- Taking a floor square root commutes with division by a square, including divisor zero. -/
theorem sqrt_div_sq (value divisor : Nat) : (value / divisor ^ 2).sqrt = value.sqrt / divisor := by
  by_cases hzero : divisor = 0
  · simp [hzero]
  have hpos := Nat.pos_of_ne_zero hzero
  rw [sq]
  apply eq_of_forall_le_iff
  intro bound
  rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (Nat.mul_pos hpos hpos), Nat.le_div_iff_mul_le hpos,
    Nat.le_sqrt, mul_mul_mul_comm bound bound divisor divisor]

/-- The leading-bit position of a floor square root is half that of the radicand, rounded down. -/
theorem log2_sqrt (n : Nat) : (Nat.sqrt n).log2 = n.log2 / 2 := by
  by_cases hn : n = 0
  · simp [hn]
  have hsqrtPos : 0 < Nat.sqrt n := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hn)
  apply (Nat.log2_eq_iff (Nat.ne_of_gt hsqrtPos)).mpr
  constructor
  · rw [Nat.le_sqrt, ← Nat.pow_add]
    calc
      2 ^ (n.log2 / 2 + n.log2 / 2) ≤ 2 ^ n.log2 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ n := Nat.log2_self_le hn
  · rw [Nat.sqrt_lt, ← Nat.pow_add]
    calc
      n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
      _ ≤ 2 ^ ((n.log2 / 2 + 1) + (n.log2 / 2 + 1)) :=
        Nat.pow_le_pow_right (by decide) (by omega)

end Nat
