/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.P3109.Projection.Bridge
public import FloatLib.Floats.Formats.P3109.Projection.Rational.Direction

/-!
# Rounding-direction theorems for P3109 projection

`Format.roundFiniteToPrecision` expresses an exact finite dyadic in units of the descriptor
quantum `2^Q`, with `Q = max(floor(log2 |X|), 1 - B) - P + 1`, and then chooses between the two
integers bracketing the scaled magnitude. In `binary8p4se`, 232 has quantum 16 and sits halfway
between 224 and 240. For the deterministic modes this module proves the report's direction and
tie rules:

* `towardZero` truncates, so the result has the smaller magnitude and lies within one quantum
* `up` and `down` bracket the input from the requested side
* `nearestAway` stays within half a quantum and on a tie selects the larger magnitude
* `nearest` stays within half a quantum and on a tie keeps the lower candidate exactly when the
  report's `CodeIsEven` holds for it: the parity of its significand, or at `P = 1` a zero
  candidate or an even `Q + B`
* `toOdd` stays within one quantum, and for `P > 1` it returns an odd significand whenever
  nonzero bits were discarded

Every mode stays strictly within one quantum before saturation, including stochastic rounding
for each supplied random word. The bounds concern rational denotations at every descriptor width,
`P = 1` included. `Projection.Selection` and `Projection.Rational.Selection` give the selection
formulas.

Reference: P3109 Interim Report v4.1 (unapproved draft), §4.7.4.
-/

@[expose] public section

open FloatLib.Numerics

namespace FloatLib.Floats.Formats.P3109
namespace Format

/-- Precision rounding keeps the selected quantum exponent whenever the result is nonzero. -/
theorem roundFiniteToPrecision_exponent
    (format : Format) (mode : RoundingMode) (value : Numerics.Dyadic)
    (hresult : (format.roundFiniteToPrecision mode value).significand ≠ 0) :
    (format.roundFiniteToPrecision mode value).exponent = format.quantumExponent value := by
  have hshape := format.roundFiniteToPrecision_shape mode value
  simp only [ite_eq_right hresult] at hshape
  exact congrArg Numerics.Dyadic.exponent hshape

/--
The rounded result is an integer multiple of the quantum `2^Q`.

Together with the direction theorems below this pins the result down to one of the two grid
points bracketing the input.
-/
theorem roundFiniteToPrecision_toRat_eq_int_mul
    (format : Format) (mode : RoundingMode) (value : Numerics.Dyadic) :
    ∃ n : Int, (format.roundFiniteToPrecision mode value).toRat =
      (n : Rat) * (2 : Rat) ^ format.quantumExponent value := by
  rw [roundFiniteToPrecision_toRat]
  exact RationalRounding.roundAt_eq_int_mul _ _ _ _

/-! ## Directed modes -/

/--
`towardZero` truncates: the result never exceeds the input in magnitude and is within one
quantum of it.
-/
theorem roundFiniteToPrecision_towardZero
    (format : Format) (value : Numerics.Dyadic) :
    |(format.roundFiniteToPrecision .towardZero value).toRat| ≤ |value.toRat| ∧
      |value.toRat| <
        |(format.roundFiniteToPrecision .towardZero value).toRat| +
          (2 : Rat) ^ format.quantumExponent value := by
  rw [roundFiniteToPrecision_toRat]
  exact RationalRounding.roundAt_towardZero _ _ _

/-- Every grid point no larger in magnitude than the input is no larger than the truncation. -/
theorem roundFiniteToPrecision_towardZero_maximal
    (format : Format) (value : Numerics.Dyadic) (n : Int)
    (hn : |(n : Rat)| * (2 : Rat) ^ format.quantumExponent value ≤ |value.toRat|) :
    |(n : Rat)| * (2 : Rat) ^ format.quantumExponent value ≤
      |(format.roundFiniteToPrecision .towardZero value).toRat| := by
  rw [roundFiniteToPrecision_toRat]
  exact RationalRounding.roundAt_towardZero_maximal _ _ _ n hn

/-- `up` never rounds down and stays within one quantum above the input. -/
theorem roundFiniteToPrecision_up
    (format : Format) (value : Numerics.Dyadic) :
    value.toRat ≤ (format.roundFiniteToPrecision .up value).toRat ∧
      (format.roundFiniteToPrecision .up value).toRat <
        value.toRat + (2 : Rat) ^ format.quantumExponent value := by
  rw [roundFiniteToPrecision_toRat]
  exact RationalRounding.roundAt_up _ _ _

/-- Rounding toward negative infinity is rounding toward positive infinity of the negated input,
negated, at the level of rational values and before saturation. Zero results agree as values,
and the stored sign of a zero is not compared. -/
theorem roundFiniteToPrecision_down_toRat (format : Format) (value : Numerics.Dyadic) :
    (format.roundFiniteToPrecision .down value).toRat =
      -(format.roundFiniteToPrecision .up value.neg).toRat := by
  rw [roundFiniteToPrecision_toRat, roundFiniteToPrecision_toRat, Numerics.Dyadic.neg_toRat]
  exact RationalRounding.roundAt_down_eq_neg_roundAt_up_neg _ _ _

/-- `down` never rounds up and stays within one quantum below the input. It is the `up` bracket of
the negated input, reflected. -/
theorem roundFiniteToPrecision_down
    (format : Format) (value : Numerics.Dyadic) :
    (format.roundFiniteToPrecision .down value).toRat ≤ value.toRat ∧
      value.toRat <
        (format.roundFiniteToPrecision .down value).toRat +
          (2 : Rat) ^ format.quantumExponent value := by
  rw [roundFiniteToPrecision_toRat]
  exact RationalRounding.roundAt_down _ _ _

/-- Every grid point at or above the input is at or above the `up` result. -/
theorem roundFiniteToPrecision_up_minimal
    (format : Format) (value : Numerics.Dyadic) (n : Int)
    (hn : value.toRat ≤ (n : Rat) * (2 : Rat) ^ format.quantumExponent value) :
    (format.roundFiniteToPrecision .up value).toRat ≤
      (n : Rat) * (2 : Rat) ^ format.quantumExponent value := by
  rw [roundFiniteToPrecision_toRat]
  exact RationalRounding.roundAt_up_minimal _ _ _ n hn

/-- Every grid point at or below the input is at or below the `down` result: no grid point
lies strictly between two consecutive multiples of the quantum. -/
theorem roundFiniteToPrecision_down_maximal
    (format : Format) (value : Numerics.Dyadic) (n : Int)
    (hn : (n : Rat) * (2 : Rat) ^ format.quantumExponent value ≤ value.toRat) :
    (n : Rat) * (2 : Rat) ^ format.quantumExponent value ≤
      (format.roundFiniteToPrecision .down value).toRat := by
  rw [roundFiniteToPrecision_toRat]
  exact RationalRounding.roundAt_down_maximal _ _ _ n hn

/-! ## Nearest modes -/

/-- `nearestAway` rounds to within half a quantum of the input. -/
theorem roundFiniteToPrecision_nearestAway_abs_sub_le
    (format : Format) (value : Numerics.Dyadic) :
    |(format.roundFiniteToPrecision .nearestAway value).toRat - value.toRat| ≤
      (2 : Rat) ^ format.quantumExponent value / 2 := by
  rw [roundFiniteToPrecision_toRat]
  exact RationalRounding.roundAt_nearestAway_error _ _ _

/-- On an exact tie, `nearestAway` selects the candidate of larger magnitude. -/
theorem roundFiniteToPrecision_nearestAway_tie
    (format : Format) (value : Numerics.Dyadic)
    (htie :
      |(format.roundFiniteToPrecision .nearestAway value).toRat - value.toRat| =
        (2 : Rat) ^ format.quantumExponent value / 2) :
    |value.toRat| < |(format.roundFiniteToPrecision .nearestAway value).toRat| := by
  rw [roundFiniteToPrecision_toRat] at htie ⊢
  exact RationalRounding.roundAt_nearestAway_tie _ _ _
    ((RationalRounding.roundAt_error_eq_half_iff _ _ _ _).1 htie)

/-- `nearest` rounds to within half a quantum of the input. -/
theorem roundFiniteToPrecision_nearest_abs_sub_le
    (format : Format) (value : Numerics.Dyadic) :
    |(format.roundFiniteToPrecision .nearest value).toRat - value.toRat| ≤
      (2 : Rat) ^ format.quantumExponent value / 2 := by
  rw [roundFiniteToPrecision_toRat]
  exact RationalRounding.roundAt_nearest_error _ _ _

/--
On a tie, `nearest` keeps the lower candidate exactly when the report's `CodeIsEven` holds for it.

The input is halfway between `lower * 2^Q` and `(lower + 1) * 2^Q` in magnitude, and the result
has magnitude `lower * 2^Q` if and only if `lowerCodeIsEven Q lower`, the report's `CodeIsEven`
rule (including its `P = 1` special case). The rule tests the lower candidate, so the selected one
need not have a code: the tie 248 of `binary8p4se` rounds to 256, above the largest finite value,
and saturation decides what is stored.

Reference: P3109 Interim Report v4.1 (unapproved draft), §4.7.4.
-/
theorem roundFiniteToPrecision_nearest_tie
    (format : Format) (value : Numerics.Dyadic)
    (htie :
      |(format.roundFiniteToPrecision .nearest value).toRat - value.toRat| =
        (2 : Rat) ^ format.quantumExponent value / 2) :
    ∃ lower : Nat,
      |value.toRat| = ((lower : Rat) + 1 / 2) * (2 : Rat) ^ format.quantumExponent value ∧
      (|(format.roundFiniteToPrecision .nearest value).toRat| =
          (lower : Rat) * (2 : Rat) ^ format.quantumExponent value ↔
        format.lowerCodeIsEven (format.quantumExponent value) lower = true) := by
  rw [roundFiniteToPrecision_toRat] at htie ⊢
  exact RationalRounding.roundAt_nearest_tie_magnitude _ _ _
    ((RationalRounding.roundAt_error_eq_half_iff _ _ _ _).1 htie)

private theorem parity_of_one_lt (format : Format) (quantum : Int)
    (hprecision : 1 < format.precision) :
    format.lowerCodeIsEven quantum = fun lower => decide (lower % 2 = 0) := by
  funext lower
  exact (format.lowerCodeIsEven_eq quantum lower).trans
    (RationalRounding.codeEven_of_one_lt _ _ _ _ hprecision)

/-- With more than one significand bit, a `nearest` tie yields an even significand. -/
theorem roundFiniteToPrecision_nearest_tie_even
    (format : Format) (value : Numerics.Dyadic) (hprecision : 1 < format.precision)
    (htie :
      |(format.roundFiniteToPrecision .nearest value).toRat - value.toRat| =
        (2 : Rat) ^ format.quantumExponent value / 2) :
    (format.roundFiniteToPrecision .nearest value).significand % 2 = 0 := by
  rw [roundFiniteToPrecision_toRat] at htie
  rw [roundFiniteToPrecision_significand, parity_of_one_lt _ _ hprecision]
  exact RationalRounding.roundedInteger_nearest_tie_even _ _
    ((RationalRounding.roundAt_error_eq_half_iff _ _ _ _).1 htie)

/-! ## All modes -/

/-- All precision modes, including stochastic modes at each supplied word, stay within one
dyadic-input quantum before saturation. -/
theorem roundFiniteToPrecision_error_lt_quantum (format : Format) (mode : RoundingMode)
    (value : Numerics.Dyadic) : |(format.roundFiniteToPrecision mode value).toRat - value.toRat| <
      (2 : Rat) ^ format.quantumExponent value := by
  rw [roundFiniteToPrecision_toRat]
  exact RationalRounding.roundAt_error_lt_quantum _ _ _ _

/-! ## Round to odd -/

/-- `toOdd` stays within one quantum of the input. -/
theorem roundFiniteToPrecision_toOdd_abs_sub_lt
    (format : Format) (value : Numerics.Dyadic) :
    |(format.roundFiniteToPrecision .toOdd value).toRat - value.toRat| <
      (2 : Rat) ^ format.quantumExponent value := by
  exact format.roundFiniteToPrecision_error_lt_quantum .toOdd value

/--
With more than one significand bit, `toOdd` returns an odd significand whenever rounding was
inexact.
-/
theorem roundFiniteToPrecision_toOdd_odd
    (format : Format) (value : Numerics.Dyadic) (hprecision : 1 < format.precision)
    (hinexact : (format.roundFiniteToPrecision .toOdd value).toRat ≠ value.toRat) :
    (format.roundFiniteToPrecision .toOdd value).significand % 2 = 1 := by
  rw [roundFiniteToPrecision_toRat] at hinexact
  rw [roundFiniteToPrecision_significand, parity_of_one_lt _ _ hprecision]
  exact RationalRounding.roundedInteger_toOdd_odd _ _
    (RationalRounding.fraction_pos_of_roundAt_ne _ _ _ _ hinexact)

end Format
end FloatLib.Floats.Formats.P3109
