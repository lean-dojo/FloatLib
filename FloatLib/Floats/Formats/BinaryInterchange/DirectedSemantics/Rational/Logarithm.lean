/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Scaling
public import FloatLib.Numerics.Exact.RationalLogarithm

/-!
# Binary exponent bounds for positive rational numbers

Before it rounds a positive quotient, the executable rational rounder places it between
consecutive powers of two with `Numerics.RationalBinary.floorLog2`. The numerator and denominator
may have different leading bits. `Numerics.RationalBinary` proves the bounds over a linearly
ordered semifield; this file specializes them to the real powers `bpow` used by division and
conversion.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Floats
open FloatLib.Floats.Formats.Flocq

section

/-! ## Executable power-of-two comparisons -/

/--
For a nonzero denominator, `Numerics.RationalBinary.lessThanPowerOfTwo` tests whether the
real quotient of the two natural numbers lies below a binary power.
-/
theorem lessThanPowerOfTwo_eq_true_iff
    (numerator denominator : Nat) (exponent : Int)
    (hdenominator : denominator ≠ 0) :
    Numerics.RationalBinary.lessThanPowerOfTwo numerator denominator exponent = true ↔
      (numerator : Real) / (denominator : Real) < bpow exponent :=
  Numerics.RationalBinary.lessThanPowerOfTwo_eq_true_iff (K := ℝ)
    numerator denominator exponent hdenominator

/--
`Numerics.RationalBinary.atLeastPowerOfTwo` tests whether a binary power is at most the real
quotient of two natural numbers with nonzero denominator.
-/
theorem atLeastPowerOfTwo_eq_true_iff
    (numerator denominator : Nat) (exponent : Int)
    (hdenominator : denominator ≠ 0) :
    Numerics.RationalBinary.atLeastPowerOfTwo numerator denominator exponent = true ↔
      bpow exponent ≤ (numerator : Real) / (denominator : Real) :=
  Numerics.RationalBinary.atLeastPowerOfTwo_eq_true_iff (K := ℝ)
    numerator denominator exponent hdenominator

/-! ## Coarse logarithm bounds -/

/-- Closed form for the lower coarse exponent candidate. -/
theorem bpow_log2_sub_log2_sub_one
    (numeratorLog denominatorLog : Nat) :
    bpow (Int.ofNat numeratorLog - Int.ofNat denominatorLog - 1) =
      (2 : Real) ^ numeratorLog / (2 : Real) ^ denominatorLog.succ :=
  Numerics.RationalBinary.zpow_sub_sub_one 2 two_ne_zero numeratorLog denominatorLog

/-- Closed form for the upper coarse exponent candidate. -/
theorem bpow_log2_sub_log2_add_one
    (numeratorLog denominatorLog : Nat) :
    bpow (Int.ofNat numeratorLog - Int.ofNat denominatorLog + 1) =
      (2 : Real) ^ numeratorLog.succ / (2 : Real) ^ denominatorLog :=
  Numerics.RationalBinary.zpow_sub_add_one 2 two_ne_zero numeratorLog denominatorLog

/--
The difference of the numerator and denominator leading-bit positions locates a positive quotient
within one binary exponent.
-/
theorem log2_sub_log2_bounds
    (numerator denominator : Nat)
    (hnumerator : numerator ≠ 0) (hdenominator : denominator ≠ 0) :
    let exponent :=
      Int.ofNat (Nat.log2 numerator) - Int.ofNat (Nat.log2 denominator)
    bpow (exponent - 1) ≤
        (numerator : Real) / (denominator : Real) ∧
      (numerator : Real) / (denominator : Real) <
        bpow (exponent + 1) :=
  Numerics.RationalBinary.log2_sub_log2_bounds (K := ℝ)
    numerator denominator hnumerator hdenominator

/-! ## Exact floor-logarithm characterization -/

/-- Two intervals of the form `[2^e, 2^(e+1))` containing the same value have equal exponents. -/
theorem bpow_interval_exponent_unique
    (value : Real) (left right : Int)
    (hleftLower : bpow left ≤ value)
    (hleftUpper : value < bpow (left + 1))
    (hrightLower : bpow right ≤ value)
    (hrightUpper : value < bpow (right + 1)) :
    left = right :=
  (Numerics.RationalBinary.log_eq_of_zpow_bounds (by decide : 1 < 2)
    hleftLower hleftUpper).symm.trans
    (Numerics.RationalBinary.log_eq_of_zpow_bounds (by decide : 1 < 2) hrightLower hrightUpper)

/--
`Numerics.RationalBinary.floorLog2` places a positive quotient between consecutive powers of two.
-/
theorem floorLog2_bounds
    (numerator denominator : Nat)
    (hnumerator : numerator ≠ 0) (hdenominator : denominator ≠ 0) :
    let exponent := Numerics.RationalBinary.floorLog2 numerator denominator
    bpow exponent ≤ (numerator : Real) / (denominator : Real) ∧
      (numerator : Real) / (denominator : Real) < bpow (exponent + 1) :=
  Numerics.RationalBinary.floorLog2_bounds (K := ℝ) numerator denominator hnumerator hdenominator

/-- The shift-based rational logarithm agrees with Mathlib's integer logarithm on positive
inputs. -/
theorem floorLog2_eq_int_log (numerator denominator : Nat)
    (hnumerator : numerator ≠ 0) (hdenominator : denominator ≠ 0) :
    Numerics.RationalBinary.floorLog2 numerator denominator =
      Int.log 2 ((numerator : ℝ) / denominator) :=
  Numerics.RationalBinary.floorLog2_eq_int_log (K := ℝ)
    numerator denominator hnumerator hdenominator

/-- Viewing a positive natural number as a quotient by one preserves its floor binary logarithm. -/
theorem floorLog2_den_one (n : Nat) (hn : n ≠ 0) :
    Numerics.RationalBinary.floorLog2 n 1 = (n.log2 : Int) := by
  simpa only [Nat.cast_one, div_one, Int.log_natCast, Nat.log2_eq_log_two,
    Int.ofNat_eq_natCast] using floorLog2_eq_int_log n 1 hn (by decide)

/--
A binary interval characterization determines `Numerics.RationalBinary.floorLog2`. The positive
lower bound forces a nonzero numerator and denominator.
-/
theorem floorLog2_eq_of_bounds
    (numerator denominator : Nat) (exponent : Int)
    (hlower :
      bpow exponent ≤ (numerator : Real) / (denominator : Real))
    (hupper :
      (numerator : Real) / (denominator : Real) < bpow (exponent + 1)) :
    Numerics.RationalBinary.floorLog2 numerator denominator = exponent := by
  have hpositive : 0 < (numerator : Real) / (denominator : Real) :=
    (bpow_pos exponent).trans_le hlower
  have hnumerator : numerator ≠ 0 := by
    rintro rfl
    simp at hpositive
  have hdenominator : denominator ≠ 0 := by
    rintro rfl
    simp at hpositive
  exact (floorLog2_eq_int_log numerator denominator hnumerator hdenominator).trans
    (Numerics.RationalBinary.log_eq_of_zpow_bounds (by decide : 1 < 2) hlower hupper)

/--
The leading exponent of a scaled positive rational bounds its exact real value between
consecutive binary powers.
-/
theorem scaledRatToReal_floorLog2_bounds
    (numerator denominator : Nat) (exponent : Int)
    (hnumerator : numerator ≠ 0) (hdenominator : denominator ≠ 0) :
    bpow (Numerics.RationalBinary.floorLog2 numerator denominator + exponent) ≤
        scaledRatToReal numerator denominator exponent ∧
      scaledRatToReal numerator denominator exponent <
        bpow (Numerics.RationalBinary.floorLog2 numerator denominator + exponent + 1) := by
  have hbounds :=
    floorLog2_bounds numerator denominator hnumerator hdenominator
  constructor
  · rw [bpow_add]
    exact mul_le_mul_of_nonneg_right hbounds.1 (bpow_nonneg exponent)
  · calc
      scaledRatToReal numerator denominator exponent =
          (numerator : Real) / denominator * bpow exponent := rfl
      _ < bpow (Numerics.RationalBinary.floorLog2 numerator denominator + 1) * bpow exponent :=
        mul_lt_mul_of_pos_right hbounds.2 (bpow_pos exponent)
      _ = bpow (Numerics.RationalBinary.floorLog2 numerator denominator + exponent + 1) := by
        rw [← bpow_add]
        congr 1
        ac_rfl

/-- Exact binary scaling adds its exponent to the rational floor logarithm. -/
theorem floorLog2_scaleByPowerOfTwo
    (numerator denominator : Nat) (exponent : Int)
    (hnumerator : numerator ≠ 0) (hdenominator : denominator ≠ 0) :
    Numerics.RationalBinary.floorLog2 (Numerics.RationalBinary.scaleByPowerOfTwo numerator
      denominator exponent).1
        (Numerics.RationalBinary.scaleByPowerOfTwo numerator denominator exponent).2 =
      Numerics.RationalBinary.floorLog2 numerator denominator + exponent := by
  let scaled := Numerics.RationalBinary.scaleByPowerOfTwo numerator denominator exponent
  obtain ⟨hlower, hupper⟩ :=
    scaledRatToReal_floorLog2_bounds numerator denominator exponent hnumerator hdenominator
  rw [← scaleByPowerOfTwo_real] at hlower hupper
  exact floorLog2_eq_of_bounds scaled.1 scaled.2 _ hlower hupper

/--
After moving an external binary exponent into a positive rational, its quotient stays between
the binary powers determined by the original leading exponent plus that scale.
-/
theorem scaleByPowerOfTwo_floorLog2_bounds
    (numerator denominator : Nat) (exponent : Int)
    (hnumerator : numerator ≠ 0) (hdenominator : denominator ≠ 0) :
    let scaled := Numerics.RationalBinary.scaleByPowerOfTwo numerator denominator exponent
    bpow (Numerics.RationalBinary.floorLog2 numerator denominator + exponent) ≤
        (scaled.1 : Real) / (scaled.2 : Real) ∧
      (scaled.1 : Real) / (scaled.2 : Real) <
        bpow (Numerics.RationalBinary.floorLog2 numerator denominator + exponent + 1) := by
  dsimp only
  rw [scaleByPowerOfTwo_real]
  exact scaledRatToReal_floorLog2_bounds numerator denominator exponent hnumerator hdenominator

/-! ## Comparison with a positive dyadic -/

/-- Dividing by a positive real is strictly monotone, so it preserves comparisons. -/
private theorem compare_div_one_eq_compare
    (left right : Real) (hright : 0 < right) :
    compare (left / right) 1 = compare left right := by
  have hmono : StrictMono fun value : Real => value / right :=
    fun _ _ h => div_lt_div_of_pos_right h hright
  simpa only [cmp_eq_compare, div_self hright.ne'] using hmono.cmp_map_eq left right

/-- The cast of natural numbers to the reals preserves comparisons. -/
private theorem compare_eq_compare_natCast (left right : Nat) :
    compare left right = compare (left : Real) (right : Real) := by
  simpa only [cmp_eq_compare] using (Nat.strictMono_cast.cmp_map_eq left right).symm

private theorem scaledRatToReal_div_positiveDyadic
    (numerator denominator : Nat) (exponent : Int)
    (value : Numerics.Dyadic)
    (hdenominator : denominator ≠ 0)
    (hvalueSign : value.negative = false)
    (hvalue : value.significand ≠ 0) :
    scaledRatToReal numerator denominator exponent / value.toReal =
      scaledRatToReal numerator (denominator * value.significand)
        (exponent - value.exponent) := by
  have hdenominatorReal : (denominator : Real) ≠ 0 := by
    exact_mod_cast hdenominator
  have hvalueReal : (value.significand : Real) ≠ 0 := by
    exact_mod_cast hvalue
  have hpower : bpow value.exponent ≠ 0 :=
    ne_of_gt (bpow_pos value.exponent)
  simp only [scaledRatToReal, Numerics.Dyadic.toReal,
    Numerics.Dyadic.signedSignificand, hvalueSign, Bool.false_eq_true, ite_false]
  simp only [Nat.cast_mul]
  change
    (numerator : Real) / denominator * bpow exponent /
        ((value.significand : Real) * bpow value.exponent) =
      (numerator : Real) / (denominator * value.significand) *
        bpow (exponent - value.exponent)
  rw [show bpow (exponent - value.exponent) =
      bpow exponent / bpow value.exponent by
    exact FloatLib.Floats.Formats.Flocq.bpow.sub_exp
      Numerics.binaryRadix exponent value.exponent]
  field_simp [hdenominatorReal, hvalueReal, hpower]

private theorem compareScaledPositiveMagnitude
    (numerator denominator : Nat) (exponent : Int)
    (value : Numerics.Dyadic)
    (hnumerator : numerator ≠ 0)
    (hdenominator : denominator ≠ 0)
    (hvalueSign : value.negative = false)
    (hvalue : value.significand ≠ 0) :
    let relativeExponent := exponent - value.exponent
    let scaledDenominator := denominator * value.significand
    let leadingExponent :=
      Numerics.RationalBinary.floorLog2 numerator scaledDenominator +
        relativeExponent
    let magnitudeOrder :=
      if leadingExponent < 0 then
        .lt
      else if leadingExponent > 0 then
        .gt
      else
        let scaled :=
          Numerics.RationalBinary.scaleByPowerOfTwo
            numerator scaledDenominator relativeExponent
        compare scaled.1 scaled.2
    magnitudeOrder =
      compare (scaledRatToReal numerator denominator exponent) value.toReal := by
  dsimp only
  have hscaledDenominator : denominator * value.significand ≠ 0 :=
    Nat.mul_ne_zero hdenominator hvalue
  have hvaluePositive := Dyadic.toReal_pos_of_negative_eq_false hvalueSign hvalue
  have hbounds :=
    scaledRatToReal_floorLog2_bounds numerator (denominator * value.significand)
      (exponent - value.exponent) hnumerator hscaledDenominator
  rw [← compare_div_one_eq_compare _ _ hvaluePositive,
    scaledRatToReal_div_positiveDyadic numerator denominator exponent value
      hdenominator hvalueSign hvalue]
  split_ifs with hless hgreater
  · symm
    apply compare_lt_iff_lt.mpr
    refine hbounds.2.trans_le ?_
    rw [← bpow_zero]
    exact (FloatLib.Floats.Formats.Flocq.bpow_le_bpow_iff Numerics.binaryRadix _ _).2 (by omega)
  · symm
    apply compare_gt_iff_gt.mpr
    refine lt_of_lt_of_le ?_ hbounds.1
    rw [← bpow_zero]
    exact (FloatLib.Floats.Formats.Flocq.bpow_lt_bpow_iff Numerics.binaryRadix _ _).2 hgreater
  · have hpositive :
        (0 : Real) <
          (Numerics.RationalBinary.scaleByPowerOfTwo numerator (denominator * value.significand)
            (exponent - value.exponent)).2 := by
      exact_mod_cast Nat.pos_of_ne_zero
        (Numerics.RationalBinary.scaleByPowerOfTwo_snd_ne_zero _ _ _ hscaledDenominator)
    rw [compare_eq_compare_natCast, ← compare_div_one_eq_compare _ _ hpositive,
      scaleByPowerOfTwo_real]

/--
The optimized comparison of a nonnegative scaled rational with a positive dyadic returns their
real-number ordering.

The comparison first uses the leading exponent of the ratio to the dyadic. Only when that
exponent is zero does it compare the scaled numerator and denominator.
-/
private theorem compareDyadicScaled?_false_eq_compare_of_positive
    (numerator denominator : Nat) (exponent : Int)
    (value : Numerics.Dyadic)
    (hdenominator : denominator ≠ 0)
    (hvalueSign : value.negative = false)
    (hvalue : value.significand ≠ 0) :
    Numerics.RationalBinary.compareDyadicScaled?
        false numerator denominator exponent value =
      some (compare
        (scaledRatToReal numerator denominator exponent) value.toReal) := by
  by_cases hnumerator : numerator = 0
  · subst numerator
    have hvaluePositive := Dyadic.toReal_pos_of_negative_eq_false hvalueSign hvalue
    have hcomparison :
        compare (scaledRatToReal 0 denominator exponent) value.toReal =
          .lt := by
      apply compare_lt_iff_lt.mpr
      simpa [scaledRatToReal] using hvaluePositive
    simp [Numerics.RationalBinary.compareDyadicScaled?,
      hdenominator, hvalue, hvalueSign, hcomparison]
  · simpa [Numerics.RationalBinary.compareDyadicScaled?,
      hdenominator, hnumerator, hvalue, hvalueSign] using
      compareScaledPositiveMagnitude
        numerator denominator exponent value hnumerator hdenominator
          hvalueSign hvalue

/-! ## Comparison with an arbitrary dyadic -/

/-- Negation is strictly antitone, so it reverses comparisons. -/
private theorem compare_neg_neg_eq_swap (left right : Real) :
    compare (-left) (-right) = (compare left right).swap := by
  have hanti : StrictAnti fun value : Real => -value := fun _ _ h => neg_lt_neg h
  rw [← cmp_eq_compare, ← cmp_eq_compare, hanti.cmp_map_eq, cmp_swap]

private theorem dyadic_toReal_eq_zero (value : Numerics.Dyadic)
    (hvalue : value.significand = 0) :
    value.toReal = 0 := by
  simp [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand, hvalue]

private theorem dyadic_toReal_neg (value : Numerics.Dyadic)
    (hvalueSign : value.negative = true) :
    value.toReal = -({ value with negative := false } : Numerics.Dyadic).toReal := by
  simp [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand, hvalueSign]

/--
The optimized comparison of a signed scaled rational with an arbitrary dyadic returns their
real-number ordering whenever the denominator is nonzero.

Zero operands and opposite signs are decided from the signs alone. Two negative operands compare
their magnitudes in reverse order, which reduces to the comparison of two positive values.
-/
theorem compareDyadicScaled?_eq_compare
    (negative : Bool) (numerator denominator : Nat) (exponent : Int)
    (value : Numerics.Dyadic) (hdenominator : denominator ≠ 0) :
    Numerics.RationalBinary.compareDyadicScaled?
        negative numerator denominator exponent value =
      some (compare (signedScaledRatToReal negative numerator denominator exponent)
        value.toReal) := by
  by_cases hnumerator : numerator = 0
  · subst numerator
    have hzero : signedScaledRatToReal negative 0 denominator exponent = 0 := by
      cases negative <;> simp [signedScaledRatToReal, scaledRatToReal]
    rw [hzero]
    by_cases hvalue : value.significand = 0
    · simp [Numerics.RationalBinary.compareDyadicScaled?, hdenominator, hvalue,
        dyadic_toReal_eq_zero value hvalue]
    · cases hvalueSign : value.negative
      · simp [Numerics.RationalBinary.compareDyadicScaled?, hdenominator, hvalue, hvalueSign,
          compare_lt_iff_lt.mpr (Dyadic.toReal_pos_of_negative_eq_false hvalueSign hvalue)]
      · simp [Numerics.RationalBinary.compareDyadicScaled?, hdenominator, hvalue, hvalueSign,
          compare_gt_iff_gt.mpr (Dyadic.toReal_lt_zero_of_negative_eq_true hvalueSign hvalue)]
  · have hrational := scaledRatToReal_pos numerator denominator exponent hnumerator hdenominator
    by_cases hvalue : value.significand = 0
    · cases negative
      · simp [Numerics.RationalBinary.compareDyadicScaled?, hdenominator, hnumerator, hvalue,
          signedScaledRatToReal, dyadic_toReal_eq_zero value hvalue,
          compare_gt_iff_gt.mpr hrational]
      · simp [Numerics.RationalBinary.compareDyadicScaled?, hdenominator, hnumerator, hvalue,
          signedScaledRatToReal, dyadic_toReal_eq_zero value hvalue,
          compare_lt_iff_lt.mpr (neg_lt_zero.mpr hrational)]
    · cases negative <;> cases hvalueSign : value.negative
      · simpa [signedScaledRatToReal] using
          compareDyadicScaled?_false_eq_compare_of_positive numerator denominator exponent value
            hdenominator hvalueSign hvalue
      · have hnegative := Dyadic.toReal_lt_zero_of_negative_eq_true hvalueSign hvalue
        simp [Numerics.RationalBinary.compareDyadicScaled?, hdenominator, hnumerator, hvalue,
          hvalueSign, signedScaledRatToReal, compare_gt_iff_gt.mpr (hnegative.trans hrational)]
      · have hpositive := Dyadic.toReal_pos_of_negative_eq_false hvalueSign hvalue
        simp [Numerics.RationalBinary.compareDyadicScaled?, hdenominator, hnumerator, hvalue,
          hvalueSign, signedScaledRatToReal,
          compare_lt_iff_lt.mpr ((neg_lt_zero.mpr hrational).trans hpositive)]
      · have hfalse :=
          compareDyadicScaled?_false_eq_compare_of_positive numerator denominator exponent
            { value with negative := false } hdenominator rfl hvalue
        have hunfold :
            Numerics.RationalBinary.compareDyadicScaled? true numerator denominator exponent
                value =
              (Numerics.RationalBinary.compareDyadicScaled? false numerator denominator exponent
                { value with negative := false }).map Ordering.swap := by
          simp [Numerics.RationalBinary.compareDyadicScaled?, hdenominator, hnumerator, hvalue,
            hvalueSign]
        rw [hunfold, hfalse, dyadic_toReal_neg value hvalueSign]
        simp [signedScaledRatToReal, compare_neg_neg_eq_swap]


/--
The optimized comparison of a nonnegative scaled rational with any dyadic returns their real-number
ordering whenever the denominator is nonzero.
-/
theorem compareDyadicScaled?_false_eq_compare
    (numerator denominator : Nat) (exponent : Int)
    (value : Numerics.Dyadic)
    (hdenominator : denominator ≠ 0) :
    Numerics.RationalBinary.compareDyadicScaled?
        false numerator denominator exponent value =
      some (compare
        (scaledRatToReal numerator denominator exponent) value.toReal) := by
  simpa [signedScaledRatToReal] using
    compareDyadicScaled?_eq_compare false numerator denominator exponent value hdenominator

/-- Nonnegative scaled-rational comparison returns `.lt` if and only if the real order is strict. -/
theorem compareDyadicScaled?_false_eq_lt_iff
    (numerator denominator : Nat) (exponent : Int)
    (value : Numerics.Dyadic)
    (hdenominator : denominator ≠ 0) :
    Numerics.RationalBinary.compareDyadicScaled?
        false numerator denominator exponent value = some .lt ↔
      scaledRatToReal numerator denominator exponent < value.toReal := by
  rw [compareDyadicScaled?_false_eq_compare
    numerator denominator exponent value hdenominator]
  simp [compare_lt_iff_lt]

/-- Nonnegative scaled-rational comparison returns `.eq` if and only if the reals are equal. -/
theorem compareDyadicScaled?_false_eq_eq_iff
    (numerator denominator : Nat) (exponent : Int)
    (value : Numerics.Dyadic)
    (hdenominator : denominator ≠ 0) :
    Numerics.RationalBinary.compareDyadicScaled?
        false numerator denominator exponent value = some .eq ↔
      scaledRatToReal numerator denominator exponent = value.toReal := by
  rw [compareDyadicScaled?_false_eq_compare
    numerator denominator exponent value hdenominator]
  simp

/-- Nonnegative scaled-rational comparison returns `.gt` if and only if the reverse is strict. -/
theorem compareDyadicScaled?_false_eq_gt_iff
    (numerator denominator : Nat) (exponent : Int)
    (value : Numerics.Dyadic)
    (hdenominator : denominator ≠ 0) :
    Numerics.RationalBinary.compareDyadicScaled?
        false numerator denominator exponent value = some .gt ↔
      value.toReal < scaledRatToReal numerator denominator exponent := by
  rw [compareDyadicScaled?_false_eq_compare
    numerator denominator exponent value hdenominator]
  simp [compare_gt_iff_gt]

end

end Model
end FloatLib.Floats.Formats.BinaryInterchange
