/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.SpecialFunctions.ExponentialRemainder
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Gauss error function

Mathlib has no error function yet, so we define it here, on the reals:
`erf x = 2 / √π ∫₀ˣ exp (-t²) dt`
([DLMF 7.2.1](https://dlmf.nist.gov/7.2.E1)), and `erfc x = 1 - erf x` ([DLMF 7.2.2](https://dlmf.nist.gov/7.2.E2)). The rest
of the module is what a rigorous evaluation needs.

## Main statements

* `erf_neg`, `hasDerivAt_erf`, `strictMono_erf`, `tendsto_erf_atTop`: the function is odd, has
  the derivative `2 / √π exp (-x²)`, increases, and tends to one. So `-1 < erf x < 1`
  (`neg_one_lt_erf`, `erf_lt_one`), `0 < erfc x < 2` (`erfc_pos`, `erfc_lt_two`), and `erf x`
  has the sign of `x` (`erf_eq_zero_iff`, `erf_neg_iff`, `erf_pos`).
* `abs_integral_exp_neg_sq_sub_sum_le`: for `0 ≤ x` the first `n` terms of
  `∑ (-1) ^ k x ^ (2 k + 1) / (k ! (2 k + 1))` are within `x ^ (2 n + 1) / (n ! (2 n + 1))` of
  `∫₀ˣ exp (-t²) dt`, the first term left out. This is the bound that the enclosures of
  `Enclosure.erf` rest on.
* `erfc_le_exp_neg_sq`: `erfc x ≤ exp (-x²)` for `1 ≤ x`, which settles large arguments without
  the series.
* `abs_erf_sub_erf_le`: the function is Lipschitz with the constant `2 / √π`, so an error of the
  argument is at most that much larger in the value.

The series bound comes from the remainder of the exponential series at a nonpositive argument
(`exp_neg_sub_sum_bounds`), integrated once more with `nonneg_and_le_of_hasDerivAt`.

## References

* NIST Digital Library of Mathematical Functions, §7.2(i) and §7.6(i): https://dlmf.nist.gov/7.2
-/

@[expose] public section

open Real MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace FloatLib.Numerics

/-- The Gauss error function `2 / √π ∫₀ˣ exp (-t²) dt`. -/
def erf (x : ℝ) : ℝ :=
  2 / √π * ∫ t in (0 : ℝ)..x, exp (-t ^ 2)

/-- The complementary error function `1 - erf x`. -/
def erfc (x : ℝ) : ℝ := 1 - erf x

/-- The Gaussian integrand is continuous. -/
private theorem continuous_exp_neg_sq : Continuous fun t : ℝ => exp (-t ^ 2) := by
  fun_prop

/-- The error function vanishes at zero. -/
@[simp] theorem erf_zero : erf 0 = 0 := by
  simp [erf]

/-- The error function is odd. -/
theorem erf_neg (x : ℝ) : erf (-x) = -erf x := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) fun t : ℝ => exp (-t ^ 2)
  simp only [neg_sq, neg_zero] at h
  rw [erf, erf, intervalIntegral.integral_symm, ← h]
  ring

/-- The derivative of the error function is `2 / √π exp (-x²)`. -/
theorem hasDerivAt_erf (x : ℝ) : HasDerivAt erf (2 / √π * exp (-x ^ 2)) x :=
  ((continuous_exp_neg_sq.integral_hasStrictDerivAt 0 x).hasDerivAt).const_mul (2 / √π)

/-- The error function is strictly increasing. -/
theorem strictMono_erf : StrictMono erf :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_erf x).deriv]
    positivity

/-- The error function tends to one at `+∞`: the Gaussian integral over `[0, ∞)` is
`√π / 2`. -/
theorem tendsto_erf_atTop : Tendsto erf atTop (𝓝 1) := by
  have hintegrable : IntegrableOn (fun t : ℝ => exp (-1 * t ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq one_pos).integrableOn
  have hlimit := intervalIntegral_tendsto_integral_Ioi 0 hintegrable tendsto_id
  rw [integral_gaussian_Ioi, div_one] at hlimit
  simp only [neg_mul, one_mul, id] at hlimit
  have hpi : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hone : 2 / √π * (√π / 2) = 1 := by field_simp
  rw [← hone]
  exact hlimit.const_mul (2 / √π)

/-- The error function stays below one. -/
theorem erf_lt_one (x : ℝ) : erf x < 1 :=
  (strictMono_erf (lt_add_one x)).trans_le
    (strictMono_erf.monotone.ge_of_tendsto tendsto_erf_atTop (x + 1))

/-- The error function is nonnegative at a nonnegative argument. -/
theorem erf_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ erf x := by
  simpa using strictMono_erf.monotone hx

/-- The error function is positive at a positive argument. -/
theorem erf_pos {x : ℝ} (hx : 0 < x) : 0 < erf x := by
  simpa using strictMono_erf hx

/-- The error function stays above minus one. -/
theorem neg_one_lt_erf (x : ℝ) : -1 < erf x := by
  have h := erf_lt_one (-x)
  rw [erf_neg] at h
  linarith

/-- The error function vanishes at zero only. -/
theorem erf_eq_zero_iff {x : ℝ} : erf x = 0 ↔ x = 0 := by
  have h := strictMono_erf.injective.eq_iff (a := x) (b := 0)
  rwa [erf_zero] at h

/-- The error function is negative at the negative reals, and only there. -/
theorem erf_neg_iff {x : ℝ} : erf x < 0 ↔ x < 0 := by
  have h := strictMono_erf.lt_iff_lt (a := x) (b := 0)
  rwa [erf_zero] at h

/-- The complementary error function is positive. -/
theorem erfc_pos (x : ℝ) : 0 < erfc x := sub_pos.mpr (erf_lt_one x)

/-- The complementary error function stays below two. -/
theorem erfc_lt_two (x : ℝ) : erfc x < 2 := by
  have h := neg_one_lt_erf x
  unfold erfc
  linarith

/-- The error function is Lipschitz with the constant `2 / √π`. -/
theorem abs_erf_sub_erf_le (x y : ℝ) : |erf x - erf y| ≤ 2 / √π * |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := erf) (C := 2 / √π) (s := Set.univ)
    (fun t _ => (hasDerivAt_erf t).differentiableAt)
    (fun t _ => by
      rw [(hasDerivAt_erf t).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])))
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

/-- The derivative of the remainder of the series of `∫₀ˣ exp (-t²) dt`. -/
private theorem hasDerivAt_gaussRemainder (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => (-1) ^ n * ((∫ t in (0 : ℝ)..x, exp (-t ^ 2)) -
        ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k + 1) / ((k.factorial : ℝ) * (2 * k + 1))))
      ((-1) ^ n * (exp (-x ^ 2) - ∑ k ∈ Finset.range n, (-x ^ 2) ^ k / (k.factorial : ℝ))) x := by
  have hintegral : HasDerivAt (fun x : ℝ => ∫ t in (0 : ℝ)..x, exp (-t ^ 2)) (exp (-x ^ 2)) x :=
    (continuous_exp_neg_sq.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hsum : HasDerivAt
      (fun x : ℝ => ∑ k ∈ Finset.range n,
        (-1) ^ k * x ^ (2 * k + 1) / ((k.factorial : ℝ) * (2 * k + 1)))
      (∑ k ∈ Finset.range n, (-x ^ 2) ^ k / (k.factorial : ℝ)) x := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h := ((hasDerivAt_pow (2 * k + 1) x).const_mul ((-1 : ℝ) ^ k)).div_const
      ((k.factorial : ℝ) * (2 * k + 1))
    convert h using 1
    have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hf : ((k.factorial : ℝ)) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]
    rw [neg_pow, ← pow_mul]
    push_cast
    field_simp
  exact (hintegral.sub hsum).const_mul _

/-- **The series of the Gaussian integral.** For `0 ≤ x`, the first `n` terms of
`∑ (-1) ^ k x ^ (2 k + 1) / (k ! (2 k + 1))` are within `x ^ (2 n + 1) / (n ! (2 n + 1))` of
`∫₀ˣ exp (-t²) dt`. -/
theorem abs_integral_exp_neg_sq_sub_sum_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |(∫ t in (0 : ℝ)..x, exp (-t ^ 2)) -
        ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k + 1) / ((k.factorial : ℝ) * (2 * k + 1))| ≤
      x ^ (2 * n + 1) / ((n.factorial : ℝ) * (2 * n + 1)) := by
  have h := nonneg_and_le_of_hasDerivAt (c := 1 / (n.factorial : ℝ)) (m := 2 * n)
    (f := fun x : ℝ => (-1) ^ n * ((∫ t in (0 : ℝ)..x, exp (-t ^ 2)) -
      ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k + 1) / ((k.factorial : ℝ) * (2 * k + 1))))
    (by simp)
    (fun y _ => hasDerivAt_gaussRemainder n y)
    (fun y _ => by
      have hb := exp_neg_sub_sum_bounds n (u := y ^ 2) (sq_nonneg y)
      refine ⟨hb.1, hb.2.trans_eq ?_⟩
      rw [← pow_mul, one_div, inv_mul_eq_div]) hx
  have habs : |(∫ t in (0 : ℝ)..x, exp (-t ^ 2)) -
      ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k + 1) / ((k.factorial : ℝ) * (2 * k + 1))| =
      (-1) ^ n * ((∫ t in (0 : ℝ)..x, exp (-t ^ 2)) -
        ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k + 1) / ((k.factorial : ℝ) * (2 * k + 1))) := by
    rw [← abs_of_nonneg h.1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [habs]
  refine h.2.trans_eq ?_
  push_cast
  field_simp

/-- `exp (-k) ≤ 1 / 2 ^ k` for a natural `k`. -/
theorem exp_neg_natCast_le_one_div_two_pow (k : ℕ) : exp (-(k : ℝ)) ≤ 1 / 2 ^ k := by
  have hform : exp (-(k : ℝ)) = (exp 1 ^ k)⁻¹ := by
    rw [← Real.exp_nat_mul, Real.exp_neg, mul_one]
  have htwo : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  rw [hform, one_div]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) htwo _)

/-- For `1 ≤ x`, the complementary error function is at most `exp (-x²)`. -/
theorem erfc_le_exp_neg_sq {x : ℝ} (hx : 1 ≤ x) : erfc x ≤ exp (-x ^ 2) := by
  have hpi : 1 ≤ √π := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  have hderiv : ∀ y : ℝ, HasDerivAt (fun y : ℝ => exp (-y ^ 2) - erfc y)
      (exp (-y ^ 2) * (-(2 * y)) + 2 / √π * exp (-y ^ 2)) y := by
    intro y
    have hexp : HasDerivAt (fun y : ℝ => exp (-y ^ 2)) (exp (-y ^ 2) * (-(2 * y))) y := by
      have h := ((hasDerivAt_pow 2 y).neg).exp
      simpa using h
    have herfc : HasDerivAt erfc (-(2 / √π * exp (-y ^ 2))) y :=
      (hasDerivAt_erf y).const_sub 1
    have h := hexp.fun_sub herfc
    convert h using 1
    ring
  have hantitone : AntitoneOn (fun y : ℝ => exp (-y ^ 2) - erfc y) (Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
      (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
      (fun y _ => (hderiv y).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]
    intro y hy
    rw [(hderiv y).deriv]
    have hy1 : 1 < y := hy
    have hratio : 2 / √π ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hpos := Real.exp_pos (-y ^ 2)
    nlinarith
  have hlimit : Tendsto (fun y : ℝ => exp (-y ^ 2) - erfc y) atTop (𝓝 (0 - (1 - 1))) := by
    refine Tendsto.sub ?_ (tendsto_const_nhds.sub tendsto_erf_atTop)
    refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
    exact tendsto_pow_atTop (by norm_num)
  have hge : (0 : ℝ) - (1 - 1) ≤ exp (-x ^ 2) - erfc x :=
    le_of_tendsto hlimit ((eventually_ge_atTop x).mono fun y hy =>
      hantitone (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans hy)) hy)
  linarith

end FloatLib.Numerics
