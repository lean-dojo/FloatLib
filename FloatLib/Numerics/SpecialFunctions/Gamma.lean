/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.SpecialFunctions.ExponentialRemainder
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The gamma function from Euler's integral, with bounds

Mathlib's `Real.Gamma` is Euler's integral `∫₀^∞ t ^ (a - 1) exp (-t) dt` for `0 < a`. This
module cuts the integral at `x` and bounds both parts, which is what a rigorous evaluation of
the gamma function and of its logarithm needs.

## Main statements

* `abs_integral_rpow_mul_exp_neg_sub_sum_le`: for `0 < a` and `0 ≤ x`, the lower incomplete gamma
  function `∫₀ˣ t ^ (a - 1) exp (-t) dt` is within `x ^ a x ^ n / (n ! (a + n))` of
  `x ^ a ∑ k < n, (-x) ^ k / (k ! (a + k))`
  ([DLMF 8.7.1](https://dlmf.nist.gov/8.7.E1)), the first term left out.
* `gamma_sub_integral_bounds`: for `0 < a ≤ 2` and `1 ≤ x`, the part beyond `x` is between `0`
  and `(x + 1) exp (-x)`.
* `gamma_div_rpow_bounds`: so `Γ a / x ^ a` lies between the partial sum minus the term left out
  and the partial sum plus that term plus `(x + 1) exp (-x)`.
* `gamma_add_natCast`: `Γ (x + m) = (x (x + 1) ⋯ (x + m - 1)) Γ x` when no factor vanishes, which
  carries an argument into `[1, 2)`.
* `exp_neg_natCast_le`: `exp (-n) ≤ (7 / 19) ^ n`, a rational bound on the tail at a natural
  cut.

`Numerics.lgamma x` is the logarithm of the gamma function on the reals, `log |Γ x|`. It is
Mathlib's `Real.log (Real.Gamma x)` by definition, under the name that C and the array libraries
give it. On the positive reals it is convex, so between two positive arguments it changes by at
most `2 / min u v + max u v` times their distance (`abs_lgamma_sub_lgamma_le`), which is how an
error of the argument is propagated.

## References

* NIST Digital Library of Mathematical Functions, §5.2, §5.5(i) and §8.7:
  https://dlmf.nist.gov/5.5, https://dlmf.nist.gov/8.7
-/

@[expose] public section

open Real MeasureTheory Filter Set
open scoped Topology

namespace FloatLib.Numerics

/-- `∫₀ˣ t ^ (a - 1) t ^ k dt = x ^ a x ^ k / (a + k)` for `0 < a` and `0 ≤ x`. -/
theorem integral_rpow_mul_pow {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (k : ℕ) :
    ∫ t in (0 : ℝ)..x, t ^ (a - 1) * t ^ k = x ^ a * x ^ k / (a + k) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hcongr : ∫ t in (0 : ℝ)..x, t ^ (a - 1) * t ^ k = ∫ t in (0 : ℝ)..x, t ^ (a - 1 + k) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le hx] at ht
    exact (Real.rpow_add_natCast ht.1.ne' (a - 1) k).symm
  rw [hcongr, integral_rpow (Or.inl (by linarith [hk]))]
  have hexp : a - 1 + k + 1 = a + k := by ring
  rw [hexp, Real.zero_rpow (by positivity), sub_zero, Real.rpow_add_natCast' hx (by positivity)]

/--
**The series of the lower incomplete gamma function.** For `0 < a` and `0 ≤ x`, the first `n`
terms of `x ^ a ∑ (-x) ^ k / (k ! (a + k))` are within `x ^ a x ^ n / (n ! (a + n))` of
`∫₀ˣ t ^ (a - 1) exp (-t) dt`.
-/
theorem abs_integral_rpow_mul_exp_neg_sub_sum_le {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (n : ℕ) :
    |(∫ t in (0 : ℝ)..x, t ^ (a - 1) * exp (-t)) -
        x ^ a * ∑ k ∈ Finset.range n, (-x) ^ k / ((k.factorial : ℝ) * (a + k))| ≤
      x ^ a * (x ^ n / ((n.factorial : ℝ) * (a + n))) := by
  have hpow : IntervalIntegrable (fun t : ℝ => t ^ (a - 1)) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hpolynomial :
      ∫ t in (0 : ℝ)..x, t ^ (a - 1) * ∑ k ∈ Finset.range n, (-t) ^ k / (k.factorial : ℝ) =
        x ^ a * ∑ k ∈ Finset.range n, (-x) ^ k / ((k.factorial : ℝ) * (a + k)) := by
    have hterm : ∀ k ∈ Finset.range n, IntervalIntegrable
        (fun t : ℝ => t ^ (a - 1) * ((-t) ^ k / (k.factorial : ℝ))) volume 0 x :=
      fun k _ => hpow.mul_continuousOn (by fun_prop)
    simp_rw [Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum hterm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hshape : ∀ t : ℝ, t ^ (a - 1) * ((-t) ^ k / (k.factorial : ℝ)) =
        (-1) ^ k / (k.factorial : ℝ) * (t ^ (a - 1) * t ^ k) := by
      intro t
      rw [neg_pow]
      ring
    simp_rw [hshape]
    rw [intervalIntegral.integral_const_mul, integral_rpow_mul_pow ha hx, neg_pow x k]
    have hne : a + (k : ℝ) ≠ 0 := by positivity
    field_simp
  have hremainder : IntervalIntegrable (fun t : ℝ => t ^ (a - 1) *
      ((-1) ^ n * (exp (-t) - ∑ k ∈ Finset.range n, (-t) ^ k / (k.factorial : ℝ)))) volume 0 x :=
    hpow.mul_continuousOn (by fun_prop)
  have hterm : IntervalIntegrable
      (fun t : ℝ => t ^ (a - 1) * (t ^ n / (n.factorial : ℝ))) volume 0 x :=
    hpow.mul_continuousOn (by fun_prop)
  have hlower : 0 ≤ ∫ t in (0 : ℝ)..x, t ^ (a - 1) *
      ((-1) ^ n * (exp (-t) - ∑ k ∈ Finset.range n, (-t) ^ k / (k.factorial : ℝ))) :=
    intervalIntegral.integral_nonneg hx fun t ht =>
      mul_nonneg (Real.rpow_nonneg ht.1 _) (exp_neg_sub_sum_bounds n ht.1).1
  have hupper : ∫ t in (0 : ℝ)..x, t ^ (a - 1) *
        ((-1) ^ n * (exp (-t) - ∑ k ∈ Finset.range n, (-t) ^ k / (k.factorial : ℝ))) ≤
      ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (t ^ n / (n.factorial : ℝ)) :=
    intervalIntegral.integral_mono_on hx hremainder hterm fun t ht =>
      mul_le_mul_of_nonneg_left (exp_neg_sub_sum_bounds n ht.1).2 (Real.rpow_nonneg ht.1 _)
  have hbound : ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (t ^ n / (n.factorial : ℝ)) =
      x ^ a * (x ^ n / ((n.factorial : ℝ) * (a + n))) := by
    have hshape : ∀ t : ℝ, t ^ (a - 1) * (t ^ n / (n.factorial : ℝ)) =
        1 / (n.factorial : ℝ) * (t ^ (a - 1) * t ^ n) := by
      intro t
      ring
    simp_rw [hshape]
    rw [intervalIntegral.integral_const_mul, integral_rpow_mul_pow ha hx]
    have hne : a + (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hsplit : (∫ t in (0 : ℝ)..x, t ^ (a - 1) * exp (-t)) -
        x ^ a * ∑ k ∈ Finset.range n, (-x) ^ k / ((k.factorial : ℝ) * (a + k)) =
      (-1) ^ n * ∫ t in (0 : ℝ)..x, t ^ (a - 1) *
        ((-1) ^ n * (exp (-t) - ∑ k ∈ Finset.range n, (-t) ^ k / (k.factorial : ℝ))) := by
    rw [← hpolynomial, ← intervalIntegral.integral_sub (hpow.mul_continuousOn (by fun_prop))
      (hpow.mul_continuousOn (by fun_prop)), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hsign : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    calc t ^ (a - 1) * exp (-t) -
          t ^ (a - 1) * ∑ k ∈ Finset.range n, (-t) ^ k / (k.factorial : ℝ)
        = ((-1 : ℝ) ^ n * (-1) ^ n) * (t ^ (a - 1) *
            (exp (-t) - ∑ k ∈ Finset.range n, (-t) ^ k / (k.factorial : ℝ))) := by
          rw [hsign]
          ring
      _ = _ := by ring
  rw [hsplit, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hlower]
  exact hupper.trans_eq hbound

/-- `t exp (-t)` is integrable on `(x, ∞)` for `0 ≤ x`. -/
theorem integrableOn_mul_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t : ℝ => t * exp (-t)) (Ioi x) := by
  have h := (Real.GammaIntegral_convergent (s := 2) two_pos).mono_set (Ioi_subset_Ioi hx)
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  change exp (-t) * t ^ ((2 : ℝ) - 1) = t * exp (-t)
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]

/-- `∫ₓ^∞ t exp (-t) dt = (x + 1) exp (-x)` for `0 ≤ x`. -/
theorem integral_Ioi_mul_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in Ioi x, t * exp (-t) = (x + 1) * exp (-x) := by
  have hderiv : ∀ t ∈ Ioi x, HasDerivAt (fun t : ℝ => -((t + 1) * exp (-t))) (t * exp (-t)) t := by
    intro t _
    have hlinear : HasDerivAt (fun t : ℝ => t + 1) 1 t := (hasDerivAt_id t).add_const 1
    have hexp : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h := (hlinear.mul hexp).neg
    convert h using 1
    ring
  have hintegrable := integrableOn_mul_exp_neg hx
  have hlimit : Tendsto (fun t : ℝ => -((t + 1) * exp (-t))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
      Real.tendsto_exp_neg_atTop_nhds_zero).neg
    simp only [add_zero, neg_zero] at h
    refine h.congr fun t => ?_
    ring
  have hcontinuous : ContinuousWithinAt (fun t : ℝ => -((t + 1) * exp (-t))) (Ici x) x := by
    fun_prop
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcontinuous hderiv hintegrable hlimit]
  ring

/--
**The tail of Euler's integral.** For `0 < a ≤ 2` and `1 ≤ x`, the part of the integral of
`Γ a` beyond `x` is between `0` and `(x + 1) exp (-x)`.
-/
theorem gamma_sub_integral_bounds {a x : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hx : 1 ≤ x) :
    0 ≤ Real.Gamma a - ∫ t in (0 : ℝ)..x, t ^ (a - 1) * exp (-t) ∧
      Real.Gamma a - ∫ t in (0 : ℝ)..x, t ^ (a - 1) * exp (-t) ≤ (x + 1) * exp (-x) := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hintegrable := Real.GammaIntegral_convergent ha
  have horder : (fun t : ℝ => t ^ (a - 1) * exp (-t)) = fun t => exp (-t) * t ^ (a - 1) := by
    funext t
    ring
  rw [Real.Gamma_eq_integral ha, horder,
    ← intervalIntegral.integral_Ioi_sub_Ioi hintegrable hx0, sub_sub_cancel]
  constructor
  · exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hx0.trans (le_of_lt ht)) _)
  · rw [← integral_Ioi_mul_exp_neg hx0]
    refine setIntegral_mono_on (hintegrable.mono_set (Ioi_subset_Ioi hx0))
      (integrableOn_mul_exp_neg hx0) measurableSet_Ioi fun t ht => ?_
    have ht1 : 1 ≤ t := hx.trans (le_of_lt ht)
    have hpower : t ^ (a - 1) ≤ t := by
      have h := Real.rpow_le_rpow_of_exponent_le ht1 (show a - 1 ≤ 1 by linarith)
      rwa [Real.rpow_one] at h
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hpower (Real.exp_pos _).le

/--
**`Γ a / x ^ a` from the series.** For `0 < a ≤ 2` and `1 ≤ x`, the quotient lies between the
first `n` terms of `∑ (-x) ^ k / (k ! (a + k))` minus `x ^ n / (n ! (a + n))`, and those terms
plus `x ^ n / (n ! (a + n))` plus `(x + 1) exp (-x)`.
-/
theorem gamma_div_rpow_bounds {a x : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hx : 1 ≤ x) (n : ℕ) :
    (∑ k ∈ Finset.range n, (-x) ^ k / ((k.factorial : ℝ) * (a + k))) -
        x ^ n / ((n.factorial : ℝ) * (a + n)) ≤ Real.Gamma a / x ^ a ∧
      Real.Gamma a / x ^ a ≤ (∑ k ∈ Finset.range n, (-x) ^ k / ((k.factorial : ℝ) * (a + k))) +
        x ^ n / ((n.factorial : ℝ) * (a + n)) + (x + 1) * exp (-x) := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hscale : 1 ≤ x ^ a := Real.one_le_rpow hx ha.le
  have hpos : 0 < x ^ a := by linarith
  have hseries := abs_le.mp (abs_integral_rpow_mul_exp_neg_sub_sum_le ha hx0 n)
  obtain ⟨htail0, htail⟩ := gamma_sub_integral_bounds ha ha2 hx
  have hbound : 0 ≤ (x + 1) * exp (-x) := mul_nonneg (by linarith) (Real.exp_pos _).le
  constructor
  · rw [le_div_iff₀ hpos]
    linarith [hseries.1]
  · rw [div_le_iff₀ hpos]
    nlinarith [hseries.2, hbound]

/-- `Γ (x + m) = (x (x + 1) ⋯ (x + m - 1)) Γ x` when none of the factors vanishes. -/
theorem gamma_add_natCast {x : ℝ} (m : ℕ) (hx : ∀ j < m, x + (j : ℝ) ≠ 0) :
    Real.Gamma (x + m) = (∏ j ∈ Finset.range m, (x + (j : ℝ))) * Real.Gamma x := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.prod_range_succ, Nat.cast_succ, ← add_assoc,
        Real.Gamma_add_one (hx m (Nat.lt_succ_self m)), ih fun j hj => hx j (Nat.lt_succ_of_lt hj)]
      ring

/-- `exp (-n) ≤ (7 / 19) ^ n` for a natural `n`. -/
theorem exp_neg_natCast_le (n : ℕ) : exp (-(n : ℝ)) ≤ (7 / 19 : ℝ) ^ n := by
  have hbase : exp (-1) ≤ (7 / 19 : ℝ) := by
    have h : (19 / 7 : ℝ) ≤ exp 1 := by
      have := Real.exp_one_gt_d9
      norm_num at this ⊢
      linarith
    rw [Real.exp_neg]
    calc (exp 1)⁻¹ ≤ (19 / 7 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h
      _ = 7 / 19 := by norm_num
  rw [show -(n : ℝ) = (n : ℝ) * (-1) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hbase n

/--
The logarithm of the gamma function on the reals, `log |Γ x|`: Mathlib's
`Real.log (Real.Gamma x)`. At zero and at a negative integer, where `Real.Gamma` is zero by
convention, it is zero.
-/
noncomputable def lgamma (x : ℝ) : ℝ :=
  Real.log (Real.Gamma x)

/-- `lgamma x` is the logarithm of the magnitude of `Γ x`. -/
theorem lgamma_eq_log_abs (x : ℝ) : lgamma x = Real.log |Real.Gamma x| :=
  (Real.log_abs _).symm

/-- `lgamma 1 = 0`. -/
@[simp] theorem lgamma_one : lgamma 1 = 0 := by
  rw [lgamma, Real.Gamma_one, Real.log_one]

/-- `lgamma 2 = 0`. -/
@[simp] theorem lgamma_two : lgamma 2 = 0 := by
  have h := Real.Gamma_nat_eq_factorial 1
  rw [Nat.cast_one, Nat.factorial_one, Nat.cast_one, one_add_one_eq_two] at h
  rw [lgamma, h, Real.log_one]

/-- `lgamma (t + 1) = log t + lgamma t` for `0 < t`. -/
theorem lgamma_add_one {t : ℝ} (ht : 0 < t) : lgamma (t + 1) = Real.log t + lgamma t := by
  rw [lgamma, lgamma, Real.Gamma_add_one ht.ne', Real.log_mul ht.ne' (Real.Gamma_pos_of_pos ht).ne']

/--
**`lgamma` on the positive reals changes slowly.** Between two positive arguments `u` and `v` it
changes by at most `2 / min u v + max u v` times their distance: `log Γ` is convex there, so its
slope between them is at most its slope `log v` after the larger and at least its slope
`log u` after the smaller, less the slope of the logarithm.
-/
theorem abs_lgamma_sub_lgamma_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |lgamma u - lgamma v| ≤ (2 / min u v + max u v) * |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · have h := this hv hu (le_of_not_ge huv)
    rwa [abs_sub_comm, min_comm, max_comm, abs_sub_comm v u] at h
  rcases huv.eq_or_lt with rfl | hlt
  · simp
  have hconvex : ConvexOn ℝ (Ioi 0) (Real.log ∘ Real.Gamma) := Real.convexOn_log_Gamma
  have hdist : 0 < v - u := sub_pos.mpr hlt
  have hupper : lgamma v - lgamma u ≤ Real.log v * (v - u) := by
    have h := hconvex.slope_mono_adjacent (x := u) (y := v) (z := v + 1) hu
      (show (0 : ℝ) < v + 1 by linarith) hlt (by linarith)
    simp only [Function.comp_apply, add_sub_cancel_left, div_one] at h
    have hstep := lgamma_add_one hv
    simp only [lgamma] at hstep ⊢
    rwa [div_le_iff₀ hdist, hstep, add_sub_cancel_right] at h
  have hlower : Real.log u * (v - u) ≤ lgamma (v + 1) - lgamma (u + 1) := by
    have h := hconvex.slope_mono_adjacent (x := u) (y := u + 1) (z := v + 1) hu
      (show (0 : ℝ) < v + 1 by linarith) (by linarith) (by linarith)
    simp only [Function.comp_apply, add_sub_cancel_left, div_one] at h
    have hstep := lgamma_add_one hu
    have hwidth : v + 1 - (u + 1) = v - u := by ring
    simp only [lgamma] at hstep ⊢
    rw [hwidth, le_div_iff₀ hdist] at h
    rw [hstep] at h ⊢
    rwa [add_sub_cancel_right] at h
  have hlogv : Real.log v ≤ v := (Real.log_le_sub_one_of_pos hv).trans (by linarith)
  have hlogu : 1 - 1 / u ≤ Real.log u := by
    have h := Real.one_sub_inv_le_log_of_pos hu
    rwa [inv_eq_one_div] at h
  have hratio : Real.log v - Real.log u ≤ (v - u) / u := by
    rw [← Real.log_div hv.ne' hu.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hv hu)).trans_eq ?_
    field_simp
  have hshift : lgamma v - lgamma u =
      lgamma (v + 1) - lgamma (u + 1) - (Real.log v - Real.log u) := by
    rw [lgamma_add_one hv, lgamma_add_one hu]
    ring
  rw [min_eq_left huv, max_eq_right huv, abs_sub_comm, abs_sub_comm u v,
    abs_of_pos hdist, abs_le]
  have hproduct : Real.log v * (v - u) ≤ v * (v - u) :=
    mul_le_mul_of_nonneg_right hlogv hdist.le
  have hbelow : (1 - 1 / u) * (v - u) ≤ Real.log u * (v - u) :=
    mul_le_mul_of_nonneg_right hlogu hdist.le
  have hinverse : (2 / u + v) * (v - u) = 2 * ((v - u) / u) + v * (v - u) := by
    field_simp
  have hexpand : (1 - 1 / u) * (v - u) = (v - u) - (v - u) / u := by
    field_simp
  have hquotient : 0 ≤ (v - u) / u := div_nonneg hdist.le hu.le
  have hsquare : 0 ≤ v * (v - u) := mul_nonneg hv.le hdist.le
  constructor <;> nlinarith

end FloatLib.Numerics
