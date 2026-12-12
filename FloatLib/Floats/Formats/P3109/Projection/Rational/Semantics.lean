/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Logarithm
public import FloatLib.Floats.Formats.P3109.Projection.Rational.Selection
public import FloatLib.Numerics.Exact.Dyadic.Order -- shake: keep (public reexport)
import FloatLib.Numerics.Kernel.QProof

/-!
# Exact rational meaning of report precision rounding

Rounding a rational in the report's terms needs its scaled magnitude, the floor of that, and the
fractional part. The executable scale, quotient, and remainder are those three quantities, with
nothing approximated. The resulting formula is the same for every rounding mode and every supplied
stochastic word. Binary exponent bounds pin down the selected logarithm, so no real-valued
computation is needed to approximate it.

Reference: P3109 unapproved interim report v4.1, 14 September 2026, §4.7.4.
-/

@[expose] public section

open FloatLib.Numerics

namespace FloatLib.Floats.Formats.P3109.RationalRounding

/-- A rational `numerator / denominator` scaled by `2 ^ exponent` is below `2 ^ k` when its leading
binary exponent after scaling stays below `k`: the scaled numerator is less than `2 ^ k` times the
scaled denominator. A zero numerator scales to zero and needs no exponent condition. -/
theorem scaleByPowerOfTwo_fst_lt_pow_mul_snd (numerator denominator : Nat) (exponent : Int)
    (k : Nat) (hdenominator : denominator ≠ 0)
    (hk : numerator ≠ 0 →
      RationalBinary.floorLog2 numerator denominator + exponent + 1 ≤ Int.ofNat k) :
    (RationalBinary.scaleByPowerOfTwo numerator denominator exponent).1 <
      2 ^ k * (RationalBinary.scaleByPowerOfTwo numerator denominator exponent).2 := by
  have hden := RationalBinary.scaleByPowerOfTwo_snd_ne_zero
    numerator denominator exponent hdenominator
  by_cases hnumerator : numerator = 0
  · subst hnumerator
    have hz : (RationalBinary.scaleByPowerOfTwo 0 denominator exponent).1 = 0 := by
      cases exponent <;> simp
    rw [hz]
    exact Nat.mul_pos (Nat.two_pow_pos k) (Nat.pos_of_ne_zero hden)
  have hbounds := BinaryInterchange.Model.scaleByPowerOfTwo_floorLog2_bounds
    numerator denominator exponent hnumerator hdenominator
  have hratio : ((RationalBinary.scaleByPowerOfTwo numerator denominator exponent).1 : Real) /
      (RationalBinary.scaleByPowerOfTwo numerator denominator exponent).2 < (2 ^ k : Nat) := by
    calc
      _ < BinaryInterchange.Model.bpow
          (RationalBinary.floorLog2 numerator denominator + exponent + 1) := hbounds.2
      _ ≤ BinaryInterchange.Model.bpow (Int.ofNat k) :=
        (Flocq.bpow_le_bpow_iff binaryRadix _ _).2 (hk hnumerator)
      _ = (2 ^ k : Nat) := by
        simpa [BinaryInterchange.Model.pow2_eq_two_pow] using BinaryInterchange.Model.bpow_ofNat k
  have hdenReal : (0 : Real) <
      (RationalBinary.scaleByPowerOfTwo numerator denominator exponent).2 := by
    exact_mod_cast Nat.pos_of_ne_zero hden
  exact_mod_cast (div_lt_iff₀ hdenReal).mp hratio

/-- At the precision quantum, the exact quotient is below `2^precision`, and a zero numerator gives
the quotient zero. Clamping the leading exponent to the minimum normal exponent can only decrease
the quotient. The bound depends on these two parameters alone, and on no encoding or saturation
policy. -/
theorem quotientFloor_lt_precision (precision : Nat) (minimumNormalExponent : Int)
    (numerator denominator : Nat) (hdenominator : denominator ≠ 0) :
    let leading := RationalBinary.floorLog2 numerator denominator
    let quantum := max leading minimumNormalExponent - Int.ofNat precision + 1
    let scaled := RationalBinary.scaleByPowerOfTwo numerator denominator (-quantum)
    scaled.1 / scaled.2 < 2 ^ precision := by
  intro leading quantum scaled
  have hden := RationalBinary.scaleByPowerOfTwo_snd_ne_zero
    numerator denominator (-quantum) hdenominator
  exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hden)).2
    (scaleByPowerOfTwo_fst_lt_pow_mul_snd numerator denominator (-quantum) precision hdenominator
      fun _ => by dsimp only [quantum, leading]; omega)

/-- Apply the sign of the input to a nonnegative candidate. -/
def signed (negative : Bool) (magnitude : Rat) : Rat :=
  if negative then -magnitude else magnitude

/-- The report's real-valued significand, which is rational for a rational input. -/
def scaledMagnitude (value : Rat) (quantum : Int) : Rat :=
  |value| * (2 : Rat) ^ (-quantum)

/-- Report parity of the lower code, including its exceptional precision-one rule. -/
def codeEven (precision bias : Nat) (quantum : Int) (lower : Nat) : Bool :=
  if 1 < precision then decide (lower % 2 = 0)
  else decide (lower = 0 ∨ (quantum + (bias : Int)) % 2 = 0)

/-- Report selection between the two adjacent integer significands. -/
def roundedInteger (mode : RoundingMode) (negative : Bool) (parity : Nat → Bool)
    (scaled : Rat) : Nat :=
  let lower := ⌊scaled⌋₊
  if RoundingFormula.roundAway mode negative (parity lower) (scaled - lower) then lower + 1 else
    lower

/-- Precision rounding at a specified quantum, expressed by mathematical floor and fraction. -/
def roundAt (mode : RoundingMode) (quantum : Int) (parity : Nat → Bool) (value : Rat) : Rat :=
  signed (value.num < 0)
    ((roundedInteger mode (value.num < 0) parity (scaledMagnitude value quantum) : Rat) *
      (2 : Rat) ^ quantum)

/-- The report quantum uses the actual precision and exponent bias. -/
def quantum (precision bias : Nat) (value : Rat) : Int :=
  max (RationalBinary.floorLog2 value.num.natAbs value.den) (1 - (bias : Int)) -
    (precision : Int) + 1

/-- Mathematical report precision rounding of a finite rational. -/
def round (precision bias : Nat) (mode : RoundingMode) (value : Rat) : Rat :=
  roundAt mode (quantum precision bias value)
    (codeEven precision bias (quantum precision bias value)) value

/-- The absolute numerator over the positive denominator is the magnitude. -/
theorem magnitude_eq_ratio (value : Rat) :
    |value| = (value.num.natAbs : Rat) / value.den :=
  Kernel.Q.abs_eq_natAbs_div value

/-- The stored numerator sign is the sign of the rational input. -/
theorem signed_abs (value : Rat) : signed (value.num < 0) |value| = value := by
  by_cases hn : value.num < 0
  · have hv : value < 0 := Rat.num_neg.mp hn
    simp [signed, hn, abs_of_neg hv]
  · have hv : 0 ≤ value := Rat.num_nonneg.mp (by omega)
    simp [signed, hn, abs_of_nonneg hv]

/-- Moving a binary exponent into an integer quotient preserves its exact rational value. -/
theorem scaleByPowerOfTwo_rat (numerator denominator : Nat) (exponent : Int) :
    ((RationalBinary.scaleByPowerOfTwo numerator denominator exponent).1 : Rat) /
        (RationalBinary.scaleByPowerOfTwo numerator denominator exponent).2 =
      (numerator : Rat) / denominator * (2 : Rat) ^ exponent :=
  RationalBinary.div_scaleByPowerOfTwo numerator denominator exponent

/-- The executable scaled quotient is the report's scaled magnitude. -/
theorem scaledMagnitude_eq (value : Rat) (quantum : Int) :
    scaledMagnitude value quantum =
      ((RationalBinary.scaleByPowerOfTwo value.num.natAbs value.den (-quantum)).1 : Rat) /
        (RationalBinary.scaleByPowerOfTwo value.num.natAbs value.den (-quantum)).2 := by
  rw [scaleByPowerOfTwo_rat, scaledMagnitude, magnitude_eq_ratio]

/-- The quotient is the report's lower adjacent integer. -/
theorem floor_scaledMagnitude (value : Rat) (quantum : Int) :
    ⌊scaledMagnitude value quantum⌋₊ =
      (RationalBinary.scaleByPowerOfTwo value.num.natAbs value.den (-quantum)).1 /
        (RationalBinary.scaleByPowerOfTwo value.num.natAbs value.den (-quantum)).2 := by
  rw [scaledMagnitude_eq, Rat.natFloor_natCast_div_natCast]

/-- The remainder ratio is the fractional part itself, with no approximation. -/
theorem fraction_scaledMagnitude (value : Rat) (quantum : Int) :
    scaledMagnitude value quantum - ⌊scaledMagnitude value quantum⌋₊ =
      (((RationalBinary.scaleByPowerOfTwo value.num.natAbs value.den (-quantum)).1 %
          (RationalBinary.scaleByPowerOfTwo value.num.natAbs value.den (-quantum)).2 : Nat) : Rat) /
        (RationalBinary.scaleByPowerOfTwo value.num.natAbs value.den (-quantum)).2 := by
  have hd := RationalBinary.scaleByPowerOfTwo_snd_ne_zero
    value.num.natAbs value.den (-quantum) value.den_ne_zero
  rw [floor_scaledMagnitude, scaledMagnitude_eq,
    div_eq_quotient_add_fraction _ _ (Nat.pos_of_ne_zero hd)]
  exact add_sub_cancel_left _ _

/-- All runtime rounding modes select the report's integer candidate at the given quantum. -/
theorem select_eq_roundedInteger (mode : RoundingMode) (value : Rat) (quantum : Int)
    (parity : Nat → Bool) :
    let scaled := RationalBinary.scaleByPowerOfTwo value.num.natAbs value.den (-quantum)
    let lower := scaled.1 / scaled.2
    (if Format.Internal.roundRationalAwayWithParity mode (value.num < 0)
        (parity lower) (scaled.1 % scaled.2) scaled.2 then lower + 1 else lower) =
      roundedInteger mode (value.num < 0) parity (scaledMagnitude value quantum) := by
  have hd := RationalBinary.scaleByPowerOfTwo_snd_ne_zero
    value.num.natAbs value.den (-quantum) value.den_ne_zero
  dsimp only
  rw [roundRationalAwayWithParity_eq _ _ _ _ _ (Nat.pos_of_ne_zero hd)]
  dsimp only [roundedInteger]
  rw [fraction_scaledMagnitude, floor_scaledMagnitude]

/-- Canonicalizing a zero significand does not change the mathematical rounded value. -/
theorem normalized_toRat (negative : Bool) (significand : Nat) (exponent : Int) :
    (if significand = 0 then Numerics.Dyadic.zero
      else ⟨negative, significand, exponent⟩).toRat =
      signed negative ((significand : Rat) * (2 : Rat) ^ exponent) := by
  cases negative <;> by_cases hz : significand = 0 <;>
    simp [hz, signed, Numerics.Dyadic.toRat, Numerics.Dyadic.signedSignificand,
      Numerics.Dyadic.zero]

/-- Zero is preserved by every mode and every supplied random word. -/
@[simp] theorem roundAt_zero (mode : RoundingMode) (quantum : Int) (parity : Nat → Bool) :
    roundAt mode quantum parity 0 = 0 := by
  simp [roundAt, roundedInteger, scaledMagnitude, signed]

/-- The executable logarithm is characterized by the two consecutive enclosing powers of two. -/
theorem leadingExponent_bounds (value : Rat) (hvalue : value ≠ 0) :
    let leading := RationalBinary.floorLog2 value.num.natAbs value.den
    (2 : Rat) ^ leading ≤ |value| ∧ |value| < (2 : Rat) ^ (leading + 1) := by
  dsimp only
  rw [magnitude_eq_ratio]
  exact RationalBinary.floorLog2_bounds _ _ (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hvalue))
    value.den_ne_zero

end RationalRounding

namespace Format

/-- Executable code parity agrees with the report, including precision one and the zero code. -/
theorem lowerCodeIsEven_eq (format : Format) (quantum : Int) (lower : Nat) :
    format.lowerCodeIsEven quantum lower =
      RationalRounding.codeEven format.precision format.exponentBias quantum lower := by
  unfold lowerCodeIsEven RationalRounding.codeEven
  by_cases hp : 1 < format.precision
  · simp only [hp, ite_eq_left]
    rfl
  · simp only [hp]
    by_cases hz : lower = 0 <;> simp [hz]

/-- The rational kernel stores the selected magnitude and quantum, canonicalizing a zero
significand. This record identity holds for every supplied stochastic word as well. -/
theorem roundFiniteRatToPrecision_shape (format : Format) (mode : RoundingMode) (value : Rat) :
    let quantum := RationalRounding.quantum format.precision format.exponentBias value
    let rounded := RationalRounding.roundedInteger mode (value.num < 0)
      (format.lowerCodeIsEven quantum) (RationalRounding.scaledMagnitude value quantum)
    format.roundFiniteRatToPrecision mode value = if rounded = 0 then Numerics.Dyadic.zero
      else ⟨value.num < 0, rounded, quantum⟩ := by
  by_cases hvalue : value = 0
  · simp [hvalue, roundFiniteRatToPrecision, RationalRounding.roundedInteger,
      RationalRounding.scaledMagnitude]
  have hn : value.num.natAbs ≠ 0 := by
    simpa only [Int.natAbs_ne_zero] using Rat.num_ne_zero.mpr hvalue
  simp only [roundFiniteRatToPrecision, beq_iff_eq, hn, ite_false]
  let quantum := RationalRounding.quantum format.precision format.exponentBias value
  exact congrArg (fun rounded : Nat => if rounded = 0 then Numerics.Dyadic.zero
    else ⟨value.num < 0, rounded, quantum⟩)
    (RationalRounding.select_eq_roundedInteger mode value quantum (format.lowerCodeIsEven quantum))

/-- Every finite rational runtime result is the report's exact precision-rounding formula. -/
theorem roundFiniteRatToPrecision_toRat (format : Format) (mode : RoundingMode) (value : Rat) :
    (format.roundFiniteRatToPrecision mode value).toRat =
      RationalRounding.round format.precision format.exponentBias mode value := by
  rw [roundFiniteRatToPrecision_shape, RationalRounding.normalized_toRat, RationalRounding.round,
    RationalRounding.roundAt, funext (format.lowerCodeIsEven_eq _)]

end Format
end FloatLib.Floats.Formats.P3109
