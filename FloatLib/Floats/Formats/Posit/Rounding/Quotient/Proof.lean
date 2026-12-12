/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.Posit.Rounding.Dyadic.Proof
public import FloatLib.Floats.Formats.Posit.Rounding.Quotient.Runtime

import FloatLib.Numerics.Exact.Dyadic.Order
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

/-!
# Correctness of rational-free exact posit quotient rounding

The executable quotient rounder never builds the rational quotient. It compares candidate codes
by cross multiplication, and since multiplying dyadics keeps their integer significands and binary
exponents with no rational normalization, every comparison is exact.

Here we prove that each branch agrees with the reference rational specification: the positive-code
search, the threshold test, the ties-to-even decision, sign handling, zero, and NaR. Our last
theorem says the result is exact rational division followed by standard posit rounding.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.Posit.Model.DyadicQuotient

open FloatLib.Numerics

/-- Agreement with a rational quotient specification when both arguments are positive dyadics. -/
abbrev AgreesOnPositive {α : Type*} (compute : Numerics.Dyadic → Numerics.Dyadic → α)
    (spec : Rat → α) : Prop :=
  ∀ numerator denominator : Numerics.Dyadic,
    numerator.significand ≠ 0 → numerator.negative = false →
    denominator.significand ≠ 0 → denominator.negative = false →
    compute numerator denominator = spec (numerator.toRat / denominator.toRat)

/-- Applying the same function to the two outputs preserves positive-quotient agreement. -/
theorem AgreesOnPositive.map {α β : Type*} {compute : Numerics.Dyadic → Numerics.Dyadic → α}
    {spec : Rat → α}
    (h : AgreesOnPositive compute spec) (f : α → β) :
    AgreesOnPositive (fun n d => f (compute n d)) (f ∘ spec) :=
  fun n d hn hs hd ht => congrArg f (h n d hn hs hd ht)

/-- Exact product comparisons follow the reference rational quotient search. -/
theorem lowerCode_eq_reference
    (format : Format) (numerator denominator : FloatLib.Numerics.Dyadic)
    (hdenominator : 0 < denominator.toRat) :
    lowerCode format numerator denominator =
      Model.lowerCodeForPositive format
        (numerator.toRat / denominator.toRat) := by
  unfold lowerCode Model.lowerCodeForPositive
  congr 1
  funext code
  rw [FloatLib.Numerics.Dyadic.isLessOrEqual_eq_decide,
    FloatLib.Numerics.Dyadic.mul_toRat,
    DyadicRounding.nonnegativeDyadicAt_toRat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact (le_div_iff₀ hdenominator).symm

/--
Cross-multiplied quotient rounding selects the rational specification's positive code.
-/
theorem roundPositiveCode_eq_reference
    (format : Format) (numerator denominator : FloatLib.Numerics.Dyadic)
    (hnumeratorSignificand : numerator.significand ≠ 0)
    (hnumeratorNegative : numerator.negative = false)
    (hdenominatorSignificand : denominator.significand ≠ 0)
    (hdenominatorNegative : denominator.negative = false) :
    roundPositiveCode format numerator denominator =
      Model.roundPositiveCode format
        (numerator.toRat / denominator.toRat) := by
  have hnumeratorPositive :=
    FloatLib.Numerics.Dyadic.toRat_pos_of_significand_ne_zero
      numerator hnumeratorSignificand hnumeratorNegative
  have hdenominatorPositive :=
    FloatLib.Numerics.Dyadic.toRat_pos_of_significand_ne_zero
      denominator hdenominatorSignificand hdenominatorNegative
  have hquotientPositive :
      0 < numerator.toRat / denominator.toRat :=
    div_pos hnumeratorPositive hdenominatorPositive
  have hnumeratorBool : (numerator.significand == 0) = false :=
    beq_eq_false_iff_ne.mpr hnumeratorSignificand
  have hdenominatorBool : (denominator.significand == 0) = false :=
    beq_eq_false_iff_ne.mpr hdenominatorSignificand
  unfold roundPositiveCode roundFromLowerCode Model.roundPositiveCode
    Numerics.nearestCodeAt
  simp only [hnumeratorBool, hnumeratorNegative, hdenominatorBool,
    hdenominatorNegative, Bool.false_or, Bool.false_eq_true, ite_false,
    not_le.mpr hquotientPositive]
  simp only [FloatLib.Numerics.Dyadic.isLess_eq_decide,
    FloatLib.Numerics.Dyadic.mul_toRat,
    DyadicRounding.minPositive_toRat,
    DyadicRounding.roundingThreshold_toRat,
    decide_eq_true_eq,
    div_lt_iff₀ hdenominatorPositive,
    lt_div_iff₀ hdenominatorPositive,
    lowerCode_eq_reference format numerator denominator hdenominatorPositive]

/-- Rational-free positive quotient rounding refines the reference rational model rounder. -/
theorem roundPositive_eq_reference
    (format : Format) (numerator denominator : FloatLib.Numerics.Dyadic)
    (hnumeratorSignificand : numerator.significand ≠ 0)
    (hnumeratorNegative : numerator.negative = false)
    (hdenominatorSignificand : denominator.significand ≠ 0)
    (hdenominatorNegative : denominator.negative = false) :
    roundPositive format numerator denominator =
      Model.roundPositiveRat format
        (numerator.toRat / denominator.toRat) :=
  AgreesOnPositive.map (roundPositiveCode_eq_reference format)
    (Model.ofNatBits (format := format)) numerator denominator hnumeratorSignificand
    hnumeratorNegative hdenominatorSignificand hdenominatorNegative

/-- Standard rounding of a signed quotient of positive magnitudes, by cases on the two signs. -/
private theorem roundRat_signed_div (format : Format) {left right : Rat}
    (hleft : 0 < left) (hright : 0 < right) (leftNegative rightNegative : Bool) :
    Model.roundRat format
        ((if leftNegative then -left else left) / (if rightNegative then -right else right)) =
      if Bool.xor leftNegative rightNegative then
        Model.negate (Model.roundPositiveRat format (left / right))
      else
        Model.roundPositiveRat format (left / right) := by
  have hquotient := Model.roundRat_of_nonneg (format := format) (div_pos hleft hright).le
  cases leftNegative <;> cases rightNegative <;>
    simp [div_neg, neg_div, Model.roundRat_neg, hquotient]

/--
If the magnitude rounder agrees with `Model.roundPositiveRat` for nonzero, sign-clear operands,
`roundSignedWith` returns NaR for a zero divisor and the rationally rounded quotient otherwise.

The two exact quotient kernels differ only in their positive-magnitude rounder, so this single
proof of the exceptional cases and the four sign cases serves both.
-/
theorem roundSignedWith_eq_reference
    (format : Format)
    (roundMagnitude :
      FloatLib.Numerics.Dyadic → FloatLib.Numerics.Dyadic → Model format)
    (hmagnitude : ∀ numerator denominator : FloatLib.Numerics.Dyadic,
      numerator.significand ≠ 0 → numerator.negative = false →
      denominator.significand ≠ 0 → denominator.negative = false →
      roundMagnitude numerator denominator =
        Model.roundPositiveRat format (numerator.toRat / denominator.toRat))
    (numerator denominator : FloatLib.Numerics.Dyadic) :
    roundSignedWith format roundMagnitude numerator denominator =
      if denominator.toRat = 0 then
        Model.nar format
      else
        Model.roundRat format (numerator.toRat / denominator.toRat) := by
  by_cases hdenominator : denominator.significand = 0
  · have hdenominatorRat : denominator.toRat = 0 :=
      (FloatLib.Numerics.Dyadic.toRat_eq_zero_iff denominator).2 hdenominator
    simp [roundSignedWith, hdenominator, hdenominatorRat]
  have hdenominatorRat : denominator.toRat ≠ 0 :=
    mt (FloatLib.Numerics.Dyadic.toRat_eq_zero_iff denominator).1 hdenominator
  by_cases hnumerator : numerator.significand = 0
  · have hnumeratorRat : numerator.toRat = 0 :=
      (FloatLib.Numerics.Dyadic.toRat_eq_zero_iff numerator).2 hnumerator
    simp [roundSignedWith, hdenominator, hnumerator, hdenominatorRat, hnumeratorRat]
  have hnumeratorMagnitude : (DyadicRounding.magnitude numerator).significand ≠ 0 := by
    simpa using hnumerator
  have hdenominatorMagnitude : (DyadicRounding.magnitude denominator).significand ≠ 0 := by
    simpa using hdenominator
  rw [roundSignedWith]
  simp only [beq_eq_false_iff_ne.mpr hdenominator, beq_eq_false_iff_ne.mpr hnumerator,
    Bool.false_eq_true, ite_false, hdenominatorRat]
  rw [hmagnitude _ _ hnumeratorMagnitude rfl hdenominatorMagnitude rfl,
    DyadicRounding.toRat_eq_signed_magnitude numerator,
    DyadicRounding.toRat_eq_signed_magnitude denominator,
    roundRat_signed_div format
      (FloatLib.Numerics.Dyadic.toRat_pos_of_significand_ne_zero _ hnumeratorMagnitude rfl)
      (FloatLib.Numerics.Dyadic.toRat_pos_of_significand_ne_zero _ hdenominatorMagnitude rfl)]

/--
Signed cross-multiplied quotient rounding refines exact rational division and standard rounding.
-/
theorem round_eq_reference
    (format : Format) (numerator denominator : FloatLib.Numerics.Dyadic) :
    round format numerator denominator =
      if denominator.toRat = 0 then
        Model.nar format
      else
        Model.roundRat format (numerator.toRat / denominator.toRat) :=
  roundSignedWith_eq_reference format (roundPositive format)
    (roundPositive_eq_reference format) numerator denominator

end FloatLib.Floats.Formats.Posit.Model.DyadicQuotient
