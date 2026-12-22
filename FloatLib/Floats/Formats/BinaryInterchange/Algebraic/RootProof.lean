/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.PowerProof -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.Rounding.SqrtProof
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Finite
public import FloatLib.Numerics.SpecialFunctions.SignedRoot

/-!
# Real rounding and exceptional policies for binary roots

Reciprocal square root rounds the square root of the exact reciprocal radicand. Integer roots
round the nonnegative root of the exact magnitude, and for negative degrees they invert that
magnitude before rounding. Negative odd roots restore the sign after choosing the real branch.
Subnormal outputs and exact midpoint ties are included, and IEEE overflow is the one case left out.

The real numbers have neither signed zero nor infinity, so the zero policies get their own
theorems. In particular `rSqrt(-0)` has the negative overflow sign.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model

/-- Reciprocal square root preserves the sign of a zero pole, including negative zero. -/
theorem rSqrt_of_isZero {fmt : FloatFormat} (value : Model fmt)
    (hzero : isZero value = true) :
    rSqrt value = nativeOverflow fmt (signBit value) := by
  have hfinite := isFinite_eq_true_of_isZero_eq_true value hzero
  simp [rSqrt, chooseNaN1_none_of_isFinite value hfinite, hzero]

/-- A NaN input gives that NaN quieted, keeping its payload, at every degree, degree zero
included, where `rootn` is invalid for every input (ISO/IEC 9899:2024 F.10.4.8). -/
theorem rootn_of_isNaN {fmt : FloatFormat} (value : Model fmt) (degree : Int)
    (hnan : isNaN value = true) :
    rootn value degree = quietNaN value := by
  simp [rootn, chooseNaN1, hnan]

/-- Degree zero gives the invalid result for every input that is not a NaN, infinities and
signed zeros included; a NaN gives that NaN quieted (`rootn_of_isNaN`). -/
@[simp] theorem rootn_zero {fmt : FloatFormat} (value : Model fmt)
    (hnan : isNaN value = false) :
    rootn value 0 = invalidResult fmt := by
  simp [rootn, chooseNaN1, hnan]

/-- Odd roots retain the sign of zero, while even roots select a positive zero or positive pole. -/
theorem rootn_of_isZero {fmt : FloatFormat} (value : Model fmt) (degree : Int)
    (hzero : isZero value = true) (hdegree : degree ≠ 0) :
    rootn value degree =
      if degree < 0 then nativeOverflow fmt (signBit value && degree % 2 != 0)
      else zero fmt (signBit value && degree % 2 != 0) := by
  have hfinite := isFinite_eq_true_of_isZero_eq_true value hzero
  simp [rootn, hdegree, chooseNaN1_none_of_isFinite value hfinite, hzero]

/--
Reciprocal square root of a finite operand is one nearest-even rounding of `1 / sqrt x`. A zero
operand overflows and a negative nonzero operand is invalid, so the finite-result premise leaves
only positive operands. The reciprocal radicand is exact, so an intermediate rounded square root
cannot affect the result.
-/
theorem toReal_rSqrt_eq_roundAt {fmt : FloatFormat} (value : Model fmt)
    (hfmt : fmt.isIEEE = true) (hvalue : isFinite value = true)
    (hfinite : isFinite (rSqrt value) = true) :
    toReal (rSqrt value) = roundAt fmt (Real.sqrt (toReal value))⁻¹ := by
  have hzero : isZero value = false := by
    cases h : isZero value
    · rfl
    · simp [rSqrt_of_isZero value h,
        isFinite_nativeOverflow hfmt] at hfinite
  have hsign : signBit value = false := by
    cases h : signBit value
    · rfl
    · simp [rSqrt, chooseNaN1_none_of_isFinite value hvalue, hzero, h,
        isFinite_invalidResult hfmt] at hfinite
  obtain ⟨d, hd⟩ := exists_toDyadic?_of_isFinite hvalue
  have hdsign : d.negative = false := (sign_eq_signBit_of_toDyadic?_some hd).trans hsign
  have hq : toRat? value = some d.toRat := by simp [toRat?, hd]
  have hrad : 0 ≤ d.toRat := by
    have hreal : 0 ≤ (d.toRat : ℝ) := by
      rw [Numerics.Dyadic.cast_toRat, Numerics.Dyadic.toReal]
      simp only [Numerics.Dyadic.cast_signedSignificand, hdsign, Bool.false_eq_true,
        ite_false, one_mul]
      positivity
    exact_mod_cast hreal
  have heq : rSqrt value = AlgebraicRounding.sqrtRat fmt false d.toRat⁻¹ := by
    simp [rSqrt, chooseNaN1_none_of_isFinite value hvalue, hzero, hsign,
      isInfinite_eq_false_of_toDyadic?_some hd, hq]
  rw [heq] at hfinite ⊢
  rw [AlgebraicRounding.toReal_sqrtRat_eq_roundAt fmt hfmt false _ (inv_nonneg.mpr hrad)
    hfinite, Algebraic.toReal_of_toRat?_eq_some hq]
  simp [Real.sqrt_inv]

namespace Algebraic

/-- A real power with reciprocal integer exponent uses the inverse radicand for negative degree.
The identity uses `Real.rpow` for all rational radicands, including negative ones. -/
theorem root_radicand_rpow (q : Rat) (degree : Int) :
    ((if degree < 0 then q⁻¹ else q : Rat) : ℝ) ^ (degree.natAbs : ℝ)⁻¹ =
      (q : ℝ) ^ (degree : ℝ)⁻¹ := by
  simpa only [apply_ite (fun x : ℚ => (x : ℝ)), Rat.cast_inv] using
    Numerics.rpow_inv_natAbs (q : ℝ) degree

end Algebraic

/--
A finite integer root of a finite operand rounds the chosen real branch once.

Negative degrees are reciprocal roots. The finite-result premise excludes the invalid and pole
cases: degree zero, even roots of negative nonzero values, and negative-degree roots of zero. Zero
to a positive degree gives a zero, matching the zero real root. The absolute value and the sign
select the negative odd real branch, so the statement does not rely on the convention for real
exponentiation of negative bases.
-/
theorem toReal_rootn_eq_roundAt {fmt : FloatFormat} (value : Model fmt) (degree : Int)
    (hfmt : fmt.isIEEE = true) (hvalue : isFinite value = true)
    (hfinite : isFinite (rootn value degree) = true) :
    toReal (rootn value degree) =
      roundAt fmt (if signBit value then -(|toReal value| ^ (degree : ℝ)⁻¹)
        else |toReal value| ^ (degree : ℝ)⁻¹) := by
  have hdegree : degree ≠ 0 := by
    rintro rfl
    simp [rootn_zero value (isNaN_eq_false_of_isFinite_eq_true value hvalue),
      isFinite_invalidResult hfmt] at hfinite
  by_cases hzero : isZero value = true
  · rw [rootn_of_isZero value degree hzero hdegree] at hfinite ⊢
    rcases lt_or_gt_of_ne hdegree with hnegative | hpositive
    · simp [hnegative, isFinite_nativeOverflow hfmt] at hfinite
    · have hexponent : (degree : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hdegree)
      simp [not_lt.mpr hpositive.le, toReal_eq_zero_of_isZero value hzero,
        Real.zero_rpow hexponent]
  rw [Bool.not_eq_true] at hzero
  have hdomain : signBit value = false ∨ degree % 2 ≠ 0 := by
    by_cases hsign : signBit value = false
    · exact Or.inl hsign
    by_cases hparity : degree % 2 = 0
    · rw [Bool.not_eq_false] at hsign
      simp [rootn, hdegree, chooseNaN1_none_of_isFinite value hvalue, hzero, hsign, hparity,
        isFinite_invalidResult hfmt] at hfinite
    · exact Or.inr hparity
  obtain ⟨d, hd⟩ := exists_toDyadic?_of_isFinite hvalue
  have hq : toRat? value = some d.toRat := by simp [toRat?, hd]
  have hsign : (signBit value && degree % 2 != 0) = signBit value := by
    rcases hdomain with hs | hn
    · simp [hs]
    · simp [hn]
  have hbad : (signBit value && degree % 2 == 0) = false := by
    rcases hdomain with hs | hn
    · simp [hs]
    · simp [hn]
  let radicand := if degree < 0 then |d.toRat|⁻¹ else |d.toRat|
  have hrad : 0 ≤ radicand := by
    dsimp [radicand]
    split_ifs <;> positivity
  have heq : rootn value degree =
      AlgebraicRounding.root fmt (signBit value) radicand degree.natAbs := by
    calc
      _ = AlgebraicRounding.rootWithSqrt fmt (signBit value) radicand degree.natAbs := by
        simp [rootn, hdegree, chooseNaN1_none_of_isFinite value hvalue, hzero, hbad,
          isInfinite_eq_false_of_toDyadic?_some hd, hq, hsign, radicand]
      _ = _ := AlgebraicRounding.rootWithSqrt_eq_root fmt _ _ _
  rw [heq] at hfinite ⊢
  rw [AlgebraicRounding.toReal_root_eq_roundAt_rpow fmt hfmt _ _ _
    hrad (Int.natAbs_ne_zero.mpr hdegree) hfinite]
  have hpow : (radicand : ℝ) ^ (degree.natAbs : ℝ)⁻¹ =
      |(d.toRat : ℝ)| ^ (degree : ℝ)⁻¹ := by
    simpa only [radicand, Rat.cast_abs] using Algebraic.root_radicand_rpow |d.toRat| degree
  rw [hpow, Algebraic.toReal_of_toRat?_eq_some hq]

end FloatLib.Floats.Formats.BinaryInterchange.Model
