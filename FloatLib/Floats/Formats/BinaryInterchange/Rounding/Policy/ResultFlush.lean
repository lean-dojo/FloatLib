/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Scaling
public import FloatLib.Floats.Formats.BinaryInterchange.Model.RealSemantics
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Policy.Runtime

import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Logarithm
import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Policy.NearestAwayAgreement
import FloatLib.Floats.Formats.BinaryInterchange.Status.Tininess

/-!
# Result flushing by tininess after rounding

`UnderflowMode.flushTinyAfterRounding` first rounds with gradual underflow and then replaces the
result by the zero of its sign when the exact value is tiny after rounding, as the bit
`tinyAfterRounding` reports. This is the result rule of flush-to-zero GPU instructions such as PTX
`.ftz`. Unlike `.flushToZero`, it also flushes a value that gradual rounding carries up to the
smallest normal number while its unbounded-exponent rounding stays below it.

`lt_two_zpow_of_tinyAfterRounding` shows that the bit is set only for an exact magnitude below
the smallest normal magnitude `2 ^ minNormalExponent`, in every rounding mode. So a flushed result
is within that magnitude of the exact value, and
`abs_toReal_roundRatGeneralOfDenNeZero_flushTinyAfterRounding_sub_le` bounds the error of the
result by the error of the gradual result or `2 ^ minNormalExponent`, whichever is larger.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model.Policy

open FloatLib.Numerics

/--
The tininess boundaries of the rounding directions are at most the smallest normal magnitude:
the nearest midpoint and the unbounded-grid predecessor lie below it, and `minNormalDyadic` is it.
-/
private theorem toReal_tininessBoundaries (fmt : FloatFormat) :
    (underflowMidpoint fmt).toReal < (2 : ℝ) ^ fmt.minNormalExponent ∧
      (underflowPredecessor fmt).toReal < (2 : ℝ) ^ fmt.minNormalExponent ∧
      (minNormalDyadic fmt).toReal = (2 : ℝ) ^ fmt.minNormalExponent := by
  have hpow := Nat.two_pow_pos fmt.fracWidth
  have hfour : 1 ≤ 4 * 2 ^ fmt.fracWidth := by
    omega
  have htwo : 1 ≤ 2 * 2 ^ fmt.fracWidth := by
    omega
  have hmidpoint : (underflowMidpoint fmt).toReal =
      (4 * (2 : ℝ) ^ fmt.fracWidth - 1) * (2 : ℝ) ^ (fmt.minSubnormalExponent - 2) := by
    simp [underflowMidpoint, pow2_eq_two_pow, Nat.cast_sub hfour]
  have hpredecessor : (underflowPredecessor fmt).toReal =
      (2 * (2 : ℝ) ^ fmt.fracWidth - 1) * (2 : ℝ) ^ (fmt.minSubnormalExponent - 1) := by
    simp [underflowPredecessor, pow2_eq_two_pow, Nat.cast_sub htwo]
  have hminimum : (minNormalDyadic fmt).toReal =
      (2 : ℝ) ^ fmt.fracWidth * (2 : ℝ) ^ fmt.minSubnormalExponent := by
    simp [minNormalDyadic, pow2_eq_two_pow]
  have hnormal : (2 : ℝ) ^ fmt.minNormalExponent =
      (2 : ℝ) ^ fmt.fracWidth * (2 : ℝ) ^ fmt.minSubnormalExponent := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1
    simp [FloatFormat.minSubnormalExponent]
  have hone : (2 : ℝ) ^ (fmt.minSubnormalExponent - 1) =
      (2 : ℝ) ^ fmt.minSubnormalExponent / 2 := by
    rw [zpow_sub_one₀ (by norm_num)]
    ring
  have hsecond : (2 : ℝ) ^ (fmt.minSubnormalExponent - 2) =
      (2 : ℝ) ^ fmt.minSubnormalExponent / 4 := by
    rw [zpow_sub₀ (by norm_num)]
    norm_num
  have hscale : (0 : ℝ) < (2 : ℝ) ^ fmt.minSubnormalExponent := zpow_pos (by norm_num) _
  refine ⟨?_, ?_, ?_⟩
  · rw [hmidpoint, hsecond, hnormal]
    nlinarith
  · rw [hpredecessor, hone, hnormal]
    nlinarith
  · rw [hminimum, hnormal]

/--
The tininess bit of `.flushTinyAfterRounding` is set only for an exact magnitude below the
smallest normal magnitude `2 ^ minNormalExponent`, in every rounding mode.

The bit is computed for the engine's result under gradual underflow. At or above the smallest
normal magnitude that result is a normal value or an overflow value, so it is not tiny. Then the
bit is the IEEE 754-2019 classifier of the direction, and the boundary of each direction is at
most the smallest normal magnitude. Stochastic rounding uses the classifier of the direction that
its draw took, rounding away from zero or toward zero.
-/
theorem lt_two_zpow_of_tinyAfterRounding (fmt : FloatFormat) (rounding : RoundingMode)
    (overflow : OverflowMode) (entropy : Nat) (sign : Bool) (numerator denominator : Nat)
    (hdenominator : denominator ≠ 0)
    (htiny : tinyAfterRounding fmt rounding sign entropy numerator denominator
      (roundRatGeneralOfDenNeZero fmt
        { rounding := rounding, overflow := overflow, underflow := .gradual }
        entropy sign numerator denominator hdenominator) = true) :
    (numerator : ℝ) / denominator < (2 : ℝ) ^ fmt.minNormalExponent := by
  by_contra hlarge
  rw [not_lt] at hlarge
  have hpositive : (0 : ℝ) < (2 : ℝ) ^ fmt.minNormalExponent := zpow_pos (by norm_num) _
  have hnumerator : numerator ≠ 0 := by
    rintro rfl
    simp only [CharP.cast_eq_zero, zero_div] at hlarge
    linarith
  have hbounds := floorLog2_bounds numerator denominator hnumerator hdenominator
  dsimp only at hbounds
  simp only [bpow, FloatLib.Floats.Formats.Flocq.bpow, Numerics.binaryRadix,
    Numerics.Radix.toReal] at hbounds
  have hexponent :
      fmt.minNormalExponent ≤ Numerics.RationalBinary.floorLog2 numerator denominator := by
    by_contra hsmall
    have hpowLe : (2 : ℝ) ^ (Numerics.RationalBinary.floorLog2 numerator denominator + 1) ≤
        (2 : ℝ) ^ fmt.minNormalExponent :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith [hbounds.2]
  have hgradual : isTinyAfterRounding (roundRatGeneralOfDenNeZero fmt
      { rounding := rounding, overflow := overflow, underflow := .gradual }
      entropy sign numerator denominator hdenominator) = false := by
    unfold roundRatGeneralOfDenNeZero
    dsimp only [applyUnderflow]
    simp only [beq_iff_eq, hnumerator, ite_false]
    by_cases hover :
        Numerics.RationalBinary.floorLog2 numerator denominator > fmt.maxNormalExponent
    · simp only [hover, ite_true]
      exact isTinyAfterRounding_overflowResult fmt overflow rounding sign
    · have hsub :
          ¬Numerics.RationalBinary.floorLog2 numerator denominator < fmt.minNormalExponent := by
        omega
      simp only [hover, hsub, ite_false]
      exact isTinyAfterRounding_packRoundedNormal fmt sign _ _ _ hexponent
        (isTinyAfterRounding_overflowResult fmt overflow rounding sign)
  have hscaled : scaledRatToReal numerator denominator 0 = (numerator : ℝ) / denominator := by
    simp [scaledRatToReal, bpow, FloatLib.Floats.Formats.Flocq.bpow, Numerics.binaryRadix,
      Numerics.Radix.toReal]
  obtain ⟨hmidpoint, hpredecessor, hminimum⟩ := toReal_tininessBoundaries fmt
  have hclassifier : ∀ mode : IEEERoundingMode,
      rationalIsTinyAfterRoundingScaled fmt mode sign numerator denominator 0
        (roundRatGeneralOfDenNeZero fmt
          { rounding := rounding, overflow := overflow, underflow := .gradual }
          entropy sign numerator denominator hdenominator) = true → False := by
    intro mode htiny
    rw [rationalIsTinyAfterRoundingScaled_eq_true_iff fmt mode sign numerator denominator 0 _
      hdenominator, hgradual] at htiny
    simp only [Bool.false_eq_true, false_or, true_and] at htiny
    cases mode <;> dsimp only at htiny <;> (try split_ifs at htiny) <;>
      rw [hscaled] at htiny <;> linarith
  unfold tinyAfterRounding at htiny
  cases hmode : ieeeRoundingMode? rounding with
  | none =>
      rw [hmode] at htiny
      exact hclassifier _ htiny
  | some mode =>
      rw [hmode] at htiny
      exact hclassifier mode htiny

/--
Flushing by tininess after rounding adds at most the smallest normal magnitude to the error of a
result, in every rounding mode: the distance from the exact value `±numerator / denominator` is at
most the distance of the gradual result or `2 ^ minNormalExponent`, whichever is larger.

A result that is not flushed is the gradual result. A flushed result is a zero, and the exact
magnitude is then below `2 ^ minNormalExponent` (`lt_two_zpow_of_tinyAfterRounding`). Near the
smallest normal number this is the result error of the mode: a value in the band that gradual
rounding carries up to the smallest normal becomes zero, an error just below
`2 ^ minNormalExponent`.
-/
theorem abs_toReal_roundRatGeneralOfDenNeZero_flushTinyAfterRounding_sub_le (fmt : FloatFormat)
    (rounding : RoundingMode) (overflow : OverflowMode) (entropy : Nat) (sign : Bool)
    (numerator denominator : Nat) (hdenominator : denominator ≠ 0) :
    |toReal (roundRatGeneralOfDenNeZero fmt
        { rounding := rounding, overflow := overflow, underflow := .flushTinyAfterRounding }
        entropy sign numerator denominator hdenominator) -
        signedScaledRatToReal sign numerator denominator 0| ≤
      max |toReal (roundRatGeneralOfDenNeZero fmt
          { rounding := rounding, overflow := overflow, underflow := .gradual }
          entropy sign numerator denominator hdenominator) -
          signedScaledRatToReal sign numerator denominator 0|
        ((2 : ℝ) ^ fmt.minNormalExponent) := by
  set gradual := roundRatGeneralOfDenNeZero fmt
    { rounding := rounding, overflow := overflow, underflow := .gradual }
    entropy sign numerator denominator hdenominator
  have hflush : roundRatGeneralOfDenNeZero fmt
      { rounding := rounding, overflow := overflow, underflow := .flushTinyAfterRounding }
      entropy sign numerator denominator hdenominator =
        applyUnderflow fmt .flushTinyAfterRounding gradual
          (tinyAfterRounding fmt rounding sign entropy numerator denominator gradual) :=
    rfl
  rw [hflush]
  cases htiny : tinyAfterRounding fmt rounding sign entropy numerator denominator gradual with
  | false =>
      exact le_max_left _ _
  | true =>
      have hlt := lt_two_zpow_of_tinyAfterRounding fmt rounding overflow entropy sign
        numerator denominator hdenominator htiny
      have hexact : |signedScaledRatToReal sign numerator denominator 0| =
          (numerator : ℝ) / denominator := by
        have hnonnegative : (0 : ℝ) ≤ (numerator : ℝ) / denominator := by
          positivity
        cases sign <;>
          simp [signedScaledRatToReal, scaledRatToReal, bpow, FloatLib.Floats.Formats.Flocq.bpow,
            Numerics.binaryRadix, Numerics.Radix.toReal, abs_of_nonneg hnonnegative]
      apply le_max_of_le_right
      simp only [applyUnderflow, ↓reduceIte, toReal_zero, zero_sub, abs_neg, hexact]
      exact hlt.le

end FloatLib.Floats.Formats.BinaryInterchange.Model.Policy
