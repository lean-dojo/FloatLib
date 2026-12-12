module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Signed degrees for real powers

Mathlib defines `Real.rpow` for every real base and exponent. At a negative integer degree,
inverting the base gives the same real power as negating the exponent. At degree zero both
exponents are zero. The identity does not specify an odd root of a negative radicand.
-/

public section

namespace FloatLib.Numerics

/-- Inverting the base for negative degrees is equivalent to giving the exponent its sign. -/
theorem rpow_inv_natAbs (value : ℝ) (degree : ℤ) :
    (if degree < 0 then value⁻¹ else value) ^ (degree.natAbs : ℝ)⁻¹ =
      value ^ (degree : ℝ)⁻¹ := by
  by_cases hnegative : degree < 0
  · have hcast : (degree.natAbs : ℝ) = -(degree : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_neg hnegative, Int.cast_neg]
    rw [ite_eq_left hnegative, hcast, inv_neg, ← Real.rpow_neg_eq_inv_rpow, neg_neg]
  · rw [ite_eq_right hnegative, ← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_not_gt hnegative)]

end FloatLib.Numerics
