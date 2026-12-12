/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import Mathlib.Data.Int.Cast.Lemmas -- shake: keep (public reexport)
public import Mathlib.Data.Int.DivMod -- shake: keep (public reexport)

/-!
# Shared arithmetic for fixed-width square-root refinements

The binary32, binary64, and binary128 square-root kernels use the same affine exponent calculation
with different format constants. We record that calculation once here, so each backend proof only
supplies its descriptor-specific constants.
-/

@[expose] public section

namespace FloatLib.Floats.ExecFloat.Backends.Compiled.SqrtArithmetic

/--
The unpacked-model accuracy used by integer square root rounds up exactly when the square
remainder is larger than the lower root.

For `n = root² + remainder`, comparison with `(root + 1/2)²` reduces to comparing the integer
remainder with `root`: `remainder ≤ root` is below the midpoint, while the next integer remainder
is above it. Thus an integer radicand cannot produce a square-root midpoint tie.
-/
theorem roundedMantissa_of_sqrtRemainder (root remainder : Nat) :
    let accuracy : Float.Model.UnpackedFloat.Accuracy :=
      if remainder = 0 then
        .exact
      else
        .inexact (if remainder ≤ root then .lt else .gt)
    (Float.Model.UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy
      root accuracy).roundedMantissa =
        if remainder ≤ root then root else root + 1 := by
  dsimp only
  by_cases hremainderZero : remainder = 0
  · simp [hremainderZero,
      Float.Model.UnpackedFloat.ExtendedMantissa.accuracy,
      Float.Model.UnpackedFloat.ExtendedMantissa.roundedMantissa,
      Float.Model.UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy,
      Float.Model.UnpackedFloat.Accuracy.roundToNearestEven]
  · by_cases hremainderLe : remainder ≤ root
    · simp [hremainderZero, hremainderLe,
        Float.Model.UnpackedFloat.ExtendedMantissa.accuracy,
        Float.Model.UnpackedFloat.ExtendedMantissa.roundedMantissa,
        Float.Model.UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy,
        Float.Model.UnpackedFloat.Accuracy.roundToNearestEven]
    · simp [hremainderZero, hremainderLe,
        Float.Model.UnpackedFloat.ExtendedMantissa.accuracy,
        Float.Model.UnpackedFloat.ExtendedMantissa.roundedMantissa,
        Float.Model.UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy,
        Float.Model.UnpackedFloat.Accuracy.roundToNearestEven]

/--
Move an even affine offset through Euclidean division by two.

The balance equation says that `inputShift` and `outputOffset` describe the same exponent origin
on opposite sides of the radix point.
-/
theorem half_sub_eq
    (position inputShift outputOffset outputBias : Nat)
    (hbalance : inputShift + outputOffset = 2 * outputBias) :
    (Int.ofNat position - Int.ofNat inputShift).ediv 2 =
      Int.ofNat ((position + outputOffset) / 2) -
        Int.ofNat outputBias := by
  change (Int.ofNat position - Int.ofNat inputShift) / 2 =
    Int.ofNat ((position + outputOffset) / 2) - Int.ofNat outputBias
  have hnumerator :
      Int.ofNat position - Int.ofNat inputShift =
        Int.ofNat (position + outputOffset) -
          Int.ofNat outputBias * 2 := by
    simp only [Int.ofNat_eq_natCast, Nat.cast_add]
    omega
  rw [hnumerator, Int.sub_mul_ediv_right]
  · exact congrArg (fun value : Int => value - Int.ofNat outputBias) <|
      (Int.natCast_ediv (position + outputOffset) 2).symm
  · decide

/-- Cast a natural affine numerator before or after division by two. -/
theorem sum_natCast_ediv_two (left right offset : Nat) :
    (Int.ofNat left + Int.ofNat right + Int.ofNat offset).ediv 2 =
      Int.ofNat ((left + right + offset) / 2) := by
  have hnumerator :
      Int.ofNat left + Int.ofNat right + Int.ofNat offset =
        Int.ofNat (left + right + offset) := by
    simp only [Int.ofNat_eq_natCast, Nat.cast_add]
  rw [hnumerator]
  exact (Int.natCast_ediv (left + right + offset) 2).symm

/-- Between the minimum exponent and the half-input ceiling, the root exponent needs no clamp. -/
theorem min_max_half_eq (leading fractionBits : Nat) (input minimum : Int)
    (hlower : minimum ≤ ((leading : Int) + input) / 2 - fractionBits)
    (hupper : ((leading : Int) + input) / 2 - fractionBits ≤ input / 2) :
    min (input / 2) (max (((leading : Int) + 1 + input + 1) / 2 - (1 + fractionBits : Nat))
      minimum) = ((leading : Int) + input) / 2 - fractionBits := by
  have h : (((leading : Int) + 1 + input + 1) / 2 - (1 + fractionBits : Nat)) =
      ((leading : Int) + input) / 2 - fractionBits := by push_cast; omega
  rw [h, Int.max_eq_left hlower, Int.min_eq_right hupper]

/-- At the unclamped exponent, only the parity of the leading-bit position affects the shift. -/
theorem toNat_sub_two_mul_half_eq (leading fractionBits : Nat) (input : Int) :
    (input - 2 * (((leading : Int) + input) / 2 - fractionBits)).toNat =
      ((((leading : Int) + input) % 2) + 2 * fractionBits - leading).toNat := by
  omega

/--
Normalize the target exponent selected for a square-root result.

The hypotheses express the format-independent relationships among the encoded exponent origin,
the result bias, and the fraction width. In particular, the affine offset must leave enough room
for the normalized result significand, and the input leading bit must lie within that significand.
-/
theorem target_exponent
    (leading scale inputShift outputOffset outputBias fractionBits : Nat)
    (hleading : leading ≤ fractionBits)
    (hnormal :
      outputBias + fractionBits ≤ inputShift + outputOffset / 2)
    (hbalance : inputShift + outputOffset = 2 * outputBias) :
    min ((Int.ofNat scale - Int.ofNat inputShift).ediv 2)
        (max
          ((Int.ofNat leading + 1 +
                (Int.ofNat scale - Int.ofNat inputShift) + 1).ediv 2 -
            Int.ofNat (fractionBits + 1))
          (-Int.ofNat inputShift)) =
      (Int.ofNat leading + Int.ofNat scale +
          Int.ofNat outputOffset).ediv 2 -
        Int.ofNat outputBias - Int.ofNat fractionBits := by
  rw [sum_natCast_ediv_two, ← half_sub_eq (leading + scale) inputShift outputOffset outputBias
    hbalance]
  simp only [Int.ofNat_eq_natCast, ← Int.div_def, Nat.add_comm fractionBits 1]
  rw [min_max_half_eq leading fractionBits _ _ (by omega) (by omega)]
  push_cast
  omega

section

variable (leading scale inputShift outputOffset outputBias fractionBits : Nat)

local notation "rootExponentAt" position:arg =>
  Int.ofNat ((position + outputOffset) / 2) - Int.ofNat outputBias

local notation "shiftAt" rootExponent:arg =>
  Int.toNat (Int.ofNat scale - Int.ofNat inputShift - 2 * (rootExponent - Int.ofNat fractionBits))

/-- Number of bits to shift the square-root radicand, clamped to zero for a negative shift. -/
abbrev radicandShift : Nat :=
  let position := leading + scale
  let rootExponent := rootExponentAt position
  shiftAt rootExponent

/--
Compute the nonnegative integer shift required to align a square-root radicand.

After the exponent origins cancel, only the parity of the affine position remains. The result is
therefore twice the destination fraction width, minus the input's leading-bit position, plus one
when the affine position is odd.
-/
theorem shift_amount
    (hbalance : inputShift + outputOffset = 2 * outputBias) :
    let position := leading + scale
    let rootExponent := rootExponentAt position
    shiftAt rootExponent =
      (position + outputOffset) % 2 + 2 * fractionBits - leading := by
  dsimp only
  simp only [Int.ofNat_eq_natCast]
  omega

/-- When `inputShift + outputOffset = 2 * outputBias`, the parity of `leading + scale` selects
either the low bit of the offset or its complement as the extra bit in the radicand shift. -/
theorem radicandShift_eq_ite
    (hbalance : inputShift + outputOffset = 2 * outputBias) :
    radicandShift leading scale inputShift outputOffset outputBias fractionBits =
      if (leading + scale) % 2 = 0 then 2 * fractionBits + outputOffset % 2 - leading
      else 2 * fractionBits + (1 - outputOffset % 2) - leading := by
  calc
    _ = (leading + scale + outputOffset) % 2 + 2 * fractionBits - leading :=
      shift_amount leading scale inputShift outputOffset outputBias fractionBits hbalance
    _ = _ := by split <;> omega

/--
Express the square-root shift in terms of the input position alone when the affine offset is even.
-/
theorem shift_amount_of_even_offset
    (hbalance : inputShift + outputOffset = 2 * outputBias)
    (hoffset : outputOffset % 2 = 0) :
    let position := leading + scale
    let rootExponent := rootExponentAt position
    shiftAt rootExponent =
      if position % 2 = 0 then
        2 * fractionBits - leading
      else
        2 * fractionBits + 1 - leading := by
  simpa only [hoffset, Nat.sub_zero, Nat.sub_self, Nat.add_zero] using
    radicandShift_eq_ite leading scale inputShift outputOffset outputBias fractionBits hbalance

/--
Express the square-root shift in terms of the input position alone when the affine offset is odd.
-/
theorem shift_amount_of_odd_offset
    (hbalance : inputShift + outputOffset = 2 * outputBias)
    (hoffset : outputOffset % 2 = 1) :
    let position := leading + scale
    let rootExponent := rootExponentAt position
    shiftAt rootExponent =
      if position % 2 = 0 then
        2 * fractionBits + 1 - leading
      else
        2 * fractionBits - leading := by
  simpa only [hoffset, Nat.sub_zero, Nat.sub_self, Nat.add_zero] using
    radicandShift_eq_ite leading scale inputShift outputOffset outputBias fractionBits hbalance

end

end FloatLib.Floats.ExecFloat.Backends.Compiled.SqrtArithmetic
