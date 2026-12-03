/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.SpecialFunctions.ErfInv
public import FloatLib.Numerics.SpecialFunctions.Erfcx
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The distribution function of the standard normal distribution

`Numerics.ndtr x` is the probability that a standard normal variable is at most `x`: Mathlib's
`ProbabilityTheory.cdf` of `gaussianReal 0 1`. The name is the one of the array libraries.

## Main statements

* `ndtr_eq_erf`: `ndtr x = (1 + erf (x / √2)) / 2`, which is how the function is evaluated.
* `ndtr_zero`, `ndtr_neg`, `ndtr_pos`, `ndtr_lt_one`, `strictMono_ndtr`, `continuous_ndtr`:
  `ndtr 0 = 1 / 2`, `ndtr (-x) = 1 - ndtr x`, and the function strictly increases from `0` to
  `1`, continuously.
* `abs_ndtr_sub_ndtr_le`: it is Lipschitz with the constant `1 / √(2 π)`, the largest value of
  the density.
* `ndtr_le_exp`: `ndtr x ≤ exp (-x² / 2) / 2` for `x ≤ -√2`, and so
  `ndtr x ≤ 1 / 2 ^ (n + 1)` for `x ≤ -2` and `2 n ≤ x²` (`ndtr_le_one_div_two_pow`).
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

namespace FloatLib.Numerics

/-- The distribution function of the standard normal distribution: Mathlib's
`ProbabilityTheory.cdf` of `gaussianReal 0 1`. -/
def ndtr (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x

/-- The density of the standard normal distribution is `exp (-t² / 2) / √(2 π)`. -/
private theorem gaussianPDFReal_standard (t : ℝ) :
    gaussianPDFReal 0 1 t = (√(2 * π))⁻¹ * exp (-(1 / 2) * t ^ 2) := by
  rw [gaussianPDFReal, NNReal.coe_one, mul_one, mul_one, sub_zero]
  congr 2
  ring

/-- `ndtr x` is the integral of the density over `(-∞, x]`. -/
private theorem ndtr_eq_integral (x : ℝ) : ndtr x = ∫ t in Iic x, gaussianPDFReal 0 1 t := by
  rw [ndtr, cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Iic fun t _ => gaussianPDFReal_nonneg 0 1 t

/-- Half of the mass is below zero. -/
private theorem integral_Iic_zero : ∫ t in Iic (0 : ℝ), gaussianPDFReal 0 1 t = 1 / 2 := by
  have hneg := integral_comp_neg_Iic (0 : ℝ) (fun t => gaussianPDFReal 0 1 t)
  have heven : ∀ t : ℝ, gaussianPDFReal 0 1 (-t) = gaussianPDFReal 0 1 t := fun t => by
    rw [gaussianPDFReal_standard, gaussianPDFReal_standard, neg_sq]
  simp only [heven, neg_zero] at hneg
  rw [hneg]
  simp_rw [gaussianPDFReal_standard]
  rw [integral_const_mul, integral_gaussian_Ioi]
  have hratio : π / (1 / 2) = 2 * π := by ring
  have : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  rw [hratio]
  field_simp

/--
**The normal distribution function by the error function.** `ndtr x = (1 + erf (x / √2)) / 2`
at every real `x`.
-/
theorem ndtr_eq_erf (x : ℝ) : ndtr x = (1 + erf (x / √2)) / 2 := by
  have hintegrable : ∀ a : ℝ, IntegrableOn (fun t => gaussianPDFReal 0 1 t) (Iic a) := fun a =>
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hsplit := intervalIntegral.integral_Iic_sub_Iic (hintegrable 0) (hintegrable x)
  have hinterval : ∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 t = erf (x / √2) / 2 := by
    simp_rw [gaussianPDFReal_standard]
    rw [intervalIntegral.integral_const_mul]
    have hsubstitute : ∫ t in (0 : ℝ)..x, exp (-(1 / 2) * t ^ 2) =
        √2 * ∫ u in (0 : ℝ)..x / √2, exp (-u ^ 2) := by
      have h := intervalIntegral.integral_comp_div (f := fun u : ℝ => exp (-u ^ 2)) (a := 0)
        (b := x) (c := √2) (by positivity)
      rw [zero_div, smul_eq_mul] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      congr 1
      ring
    have hproduct : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num) π
    have : 0 < √2 := Real.sqrt_pos.mpr two_pos
    have : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
    rw [hsubstitute, erf, hproduct]
    field_simp
  rw [hinterval] at hsplit
  rw [ndtr_eq_integral]
  linarith [integral_Iic_zero]

/-- `ndtr 0 = 1 / 2`. -/
@[simp] theorem ndtr_zero : ndtr 0 = 1 / 2 := by
  rw [ndtr_eq_erf, zero_div, erf_zero, add_zero]

/-- `ndtr (-x) = 1 - ndtr x`. -/
theorem ndtr_neg (x : ℝ) : ndtr (-x) = 1 - ndtr x := by
  rw [ndtr_eq_erf, ndtr_eq_erf, neg_div, erf_neg]
  ring

/-- `ndtr x = exp (-x² / 2) erfcx (-x / √2) / 2`: the lower tail by the scaled complementary
error function, whose asymptotic expansion encloses it. -/
theorem ndtr_eq_erfcx (x : ℝ) : ndtr x = Real.exp (-(x ^ 2 / 2)) * erfcx (-x / √2) / 2 := by
  have hsquare : (-x / √2) ^ 2 = x ^ 2 / 2 := by
    rw [div_pow, neg_sq, Real.sq_sqrt (by norm_num)]
  have hcancel : Real.exp (-(x ^ 2 / 2)) * Real.exp (x ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [ndtr_eq_erf, erfcx, hsquare, erfc, neg_div, erf_neg]
  linear_combination (-(1 + erf (x / √2)) / 2) * hcancel

/-- The normal distribution function is positive. -/
theorem ndtr_pos (x : ℝ) : 0 < ndtr x := by
  rw [ndtr_eq_erf]
  linarith [neg_one_lt_erf (x / √2)]

/-- The normal distribution function stays below one. -/
theorem ndtr_lt_one (x : ℝ) : ndtr x < 1 := by
  rw [ndtr_eq_erf]
  linarith [erf_lt_one (x / √2)]

/-- The normal distribution function strictly increases. -/
theorem strictMono_ndtr : StrictMono ndtr := fun a b hab => by
  rw [ndtr_eq_erf, ndtr_eq_erf]
  have h := strictMono_erf (div_lt_div_of_pos_right hab (Real.sqrt_pos.mpr two_pos))
  linarith

/-- The normal distribution function is continuous. -/
theorem continuous_ndtr : Continuous ndtr := by
  have h : ndtr = fun x => (1 + erf (x / √2)) / 2 := funext ndtr_eq_erf
  rw [h]
  exact (continuous_const.add (continuous_erf.comp (continuous_id.div_const _))).div_const _

/-- The normal distribution function is Lipschitz with the constant `1 / √(2 π)`. -/
theorem abs_ndtr_sub_ndtr_le (u v : ℝ) : |ndtr u - ndtr v| ≤ 1 / √(2 * π) * |u - v| := by
  have h := abs_erf_sub_erf_le (u / √2) (v / √2)
  have hdifference : ndtr u - ndtr v = (erf (u / √2) - erf (v / √2)) / 2 := by
    rw [ndtr_eq_erf, ndtr_eq_erf]
    ring
  have hargument : u / √2 - v / √2 = (u - v) / √2 := by ring
  have htwo : 0 < √2 := Real.sqrt_pos.mpr two_pos
  have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hproduct : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num) π
  rw [hargument, abs_div, abs_of_pos htwo] at h
  rw [hdifference, abs_div, abs_two, hproduct]
  calc |erf (u / √2) - erf (v / √2)| / 2 ≤ 2 / √π * (|u - v| / √2) / 2 :=
        div_le_div_of_nonneg_right h (by norm_num)
    _ = 1 / (√2 * √π) * |u - v| := by field_simp

/-- For `x ≤ -√2`, the normal distribution function is at most `exp (-x² / 2) / 2`. -/
theorem ndtr_le_exp {x : ℝ} (hx : x ≤ -√2) : ndtr x ≤ exp (-x ^ 2 / 2) / 2 := by
  have htwo : 0 < √2 := Real.sqrt_pos.mpr two_pos
  have hone : 1 ≤ -x / √2 := by
    rw [le_div_iff₀ htwo]
    linarith
  have hbound := erfc_le_exp_neg_sq hone
  have hsquare : -(-x / √2) ^ 2 = -x ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hodd : erf (-x / √2) = -erf (x / √2) := by
    rw [neg_div, erf_neg]
  rw [hsquare, erfc, hodd] at hbound
  rw [ndtr_eq_erf]
  linarith

/-- For `x ≤ -2` and a natural `n` with `2 n ≤ x²`, the normal distribution function is at most
`1 / 2 ^ (n + 1)`. -/
theorem ndtr_le_one_div_two_pow {x : ℝ} (hx : x ≤ -2) {n : ℕ} (hn : 2 * (n : ℝ) ≤ x ^ 2) :
    ndtr x ≤ 1 / 2 ^ (n + 1) := by
  have hsqrt : √2 ≤ (2 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have htail := ndtr_le_exp (x := x) (by linarith)
  have hexp : exp (-x ^ 2 / 2) ≤ exp (-(n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hpower := exp_neg_natCast_le_one_div_two_pow n
  have hhalf : (1 : ℝ) / 2 ^ (n + 1) = 1 / 2 ^ n / 2 := by
    rw [pow_succ]
    field_simp
  linarith

end FloatLib.Numerics
