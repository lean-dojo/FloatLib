/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.ExecFloat.Backends.Compiled.Generic.ScaledSqrt.Runtime
public import FloatLib.Kernels.FixedWord.IntegerSquareRoot.Proof

import FloatLib.Numerics.Bitwise


/-!
# Exact square roots at the rounding scale

Integer division by a square commutes with the floor square root. Applied at a power of two, that
keeps the guard bit, and a comparison with the reconstructed square recovers the sticky bit.
Together these identities preserve the entire extended mantissa and the unpacked rounding result.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model.ScaledSqrt

open Float.Model.UnpackedFloat

/-- Dividing a radicand by an integer square commutes with its floor square root. -/
theorem sqrt_div_square (n d : Nat) : Nat.sqrt (n / (d * d)) = Nat.sqrt n / d := by
  simpa only [sq] using Nat.sqrt_div_sq n d

/-- Discarding twice as many radicand bits gives the shifted floor square root. -/
theorem sqrt_shift (n k : Nat) : Nat.sqrt (n >>> (2 * k)) = Nat.sqrt n >>> k := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hp : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by
    rw [show 2 * k = k + k by omega, pow_add]
  rw [hp, sqrt_div_square]

/-- A positive extended-mantissa shift has one guard bit and the exact discarded-bit sticky flag. -/
theorem shift_extended_succ (em : ExtendedMantissa) (k : Nat) :
    (em >>> (k + 1)) =
      ⟨em.mantissa / 2 ^ (k + 1), em.mantissa / 2 ^ k % 2 != 0,
        em.mantissa % 2 ^ k != 0 || em.roundBit || em.stickyBit⟩ := by
  induction k with
  | zero =>
    cases em
    simp [HShiftRight.hShiftRight, Nat.repeat, ExtendedMantissa.shiftRightOne, Nat.mod_one]
  | succ k ih =>
    change (k + 1 + 1).repeat ExtendedMantissa.shiftRightOne em = _
    simp only [Nat.repeat]
    change ExtendedMantissa.shiftRightOne (em >>> (k + 1)) = _
    rw [ih]
    simp only [ExtendedMantissa.shiftRightOne, Nat.pow_succ, Nat.div_div_eq_div_mul]
    congr 1
    have hmod : em.mantissa % (2 ^ k * 2) =
        em.mantissa % 2 ^ k + 2 ^ k * (em.mantissa / 2 ^ k % 2) := by
      rw [Nat.mod_mul]
    have hz : em.mantissa % (2 ^ k * 2) = 0 ↔
        em.mantissa % 2 ^ k = 0 ∧ em.mantissa / 2 ^ k % 2 = 0 := by
      rw [hmod, Nat.add_eq_zero_iff]
      simp
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.mod_two_bne_zero, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, hz, not_and,
      Nat.mod_two_not_eq_zero]
    tauto

private theorem sqrt_grid_eq_iff (n d : Nat) :
    n = (Nat.sqrt n / d * (Nat.sqrt n / d)) * (d * d) ↔
      n = Nat.sqrt n * Nat.sqrt n ∧ Nat.sqrt n % d = 0 := by
  have hmul : (Nat.sqrt n / d * (Nat.sqrt n / d)) * (d * d) =
      (Nat.sqrt n / d * d) * (Nat.sqrt n / d * d) := by ring
  constructor
  · intro h
    have hr : Nat.sqrt n = Nat.sqrt n / d * d := by
      conv_lhs => rw [h, hmul, Nat.sqrt_eq]
    constructor
    · rw [hr]
      exact h.trans hmul
    · have hdiv := Nat.mod_add_div (Nat.sqrt n) d
      rw [Nat.mul_comm d] at hdiv
      omega
  · rintro ⟨hn, hm⟩
    have hr : Nat.sqrt n = Nat.sqrt n / d * d := by
      have hdiv := Nat.mod_add_div (Nat.sqrt n) d
      rw [Nat.mul_comm d] at hdiv
      omega
    calc
      n = Nat.sqrt n * Nat.sqrt n := hn
      _ = (Nat.sqrt n / d * d) * (Nat.sqrt n / d * d) := by rw [← hr]
      _ = _ := hmul.symm

/-- The reduced radicand preserves every field of the original shifted extended mantissa. -/
theorem shifted_eq (n k : Nat) :
    shifted n k =
      (ExtendedMantissa.ofMantissaAndAccuracy (Nat.sqrt n)
        (accuracy n (Nat.sqrt n)) >>> k) := by
  let r := Nat.sqrt n
  have hz : n - r * r = 0 ↔ n = r * r := by
    have := Nat.sqrt_le n
    dsimp [r]
    omega
  cases k with
  | zero =>
    simp [shifted,
      FloatLib.Numerics.FixedWord.IntegerSquareRoot.sqrtNat_eq_sqrt,
      HShiftRight.hShiftRight, Nat.repeat]
  | succ k =>
    rw [shift_extended_succ]
    simp only [shifted,
      FloatLib.Numerics.FixedWord.IntegerSquareRoot.sqrtNat_eq_sqrt]
    rw [sqrt_shift]
    simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      Nat.div_div_eq_div_mul, Nat.pow_succ]
    have hp : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by
      rw [show 2 * k = k + k by omega, pow_add]
    rw [hp]
    have hg := sqrt_grid_eq_iff n (2 ^ k)
    by_cases hexact : n - r * r = 0
    · have hn : n = Nat.sqrt n * Nat.sqrt n := hz.mp hexact
      have hg' : n = Nat.sqrt n / 2 ^ k * (Nat.sqrt n / 2 ^ k) *
          (2 ^ k * 2 ^ k) ↔ Nat.sqrt n % 2 ^ k = 0 := by
        exact ⟨fun h => (hg.mp h).2, fun h => hg.mpr ⟨hn, h⟩⟩
      simp only [accuracy,
        show n - Nat.sqrt n * Nat.sqrt n = 0 from hexact, ite_true,
        ExtendedMantissa.ofMantissaAndAccuracy]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp [hg']
    · have hn : ¬ n = Nat.sqrt n * Nat.sqrt n := hz.not.mp hexact
      have hg' : ¬ n = Nat.sqrt n / 2 ^ k * (Nat.sqrt n / 2 ^ k) *
          (2 ^ k * 2 ^ k) := fun h => hn (hg.mp h).1
      simp only [accuracy,
        show ¬ n - Nat.sqrt n * Nat.sqrt n = 0 from hexact, ite_false]
      split <;> simp [ExtendedMantissa.ofMantissaAndAccuracy, hg']

/-- Scaling before the root preserves the complete unpacked result, including normalization. -/
theorem round_eq (spec : Float.Model.Format) (sign : Sign) (n : Nat) (e : Int) :
    round spec sign n e =
      roundWithAccuracy spec sign (Nat.sqrt n) e
        (accuracy n (Nat.sqrt n)) := by
  simp only [round, roundWithAccuracy, shiftToTargetExponent, shiftToExponent,
    Float.Model.totalExponent,
    Nat.log2_sqrt, shifted_eq]
  rfl

end FloatLib.Floats.Formats.BinaryInterchange.Model.ScaledSqrt
