/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.SpecialFunctions.Gamma
public import FloatLib.Numerics.SpecialFunctions.Hypergeometric
public import FloatLib.Numerics.SpecialFunctions.PowerSlope
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The regularized incomplete gamma functions

`Numerics.igamma a x` is the regularized lower incomplete gamma function
`P (a, x) = (∫₀ˣ t ^ (a - 1) exp (-t) dt) / Γ a`
([DLMF 8.2.4](https://dlmf.nist.gov/8.2.E4)), with Mathlib's `Real.Gamma`, and
`Numerics.igammac a x = 1 - igamma a x` is the upper one, `Q (a, x)`. The names are those of the
array libraries. The statements are for `0 < a` and `0 ≤ x`.

## Main statements

* `igamma_zero`, `igamma_nonneg`, `igamma_pos`, `igamma_lt_one`: `P (a, 0) = 0`, and
  `0 < P (a, x) < 1` for `0 < x`. So `0 < Q (a, x) ≤ 1` (`igammac_pos`, `igammac_le_one`).
* `hasDerivAt_igamma_right`: for `0 < x`, `fun t => igamma a t` has the derivative
  `x ^ (a - 1) exp (-x) / Γ a` at `x`, the density of the gamma distribution.
* `prod_hypergeometricRatio_succ`: the terms of `₁F₁ (a; a + 1; w)` at rational `a > 0` and `w`
  are `w ^ k a / (k ! (a + k))`.
* `hasSum_integral_rpow_mul_exp_neg`: for real `0 < a` and `0 ≤ x`,
  `∫₀ˣ t ^ (a - 1) exp (-t) dt = ∑ x ^ a (-x) ^ k / (k ! (a + k))`.
* `integral_rpow_mul_exp_neg_eq_hypergeometric`: for rational `a > 0` and `x ≥ 0`,
  `∫₀ˣ t ^ (a - 1) exp (-t) dt = x ^ a / a * ₁F₁ (a; a + 1; -x)`
  ([DLMF 8.5.1](https://dlmf.nist.gov/8.5.E1)), so the function is
  known by the series family.
* `igamma_eq_exp_mul`: for `0 < x` also, `P (a, x) = exp (a log x - lgamma (a + 1)) *
  ₁F₁ (a; a + 1; -x)`, the form that is evaluated.
* `abs_igamma_sub_igamma_le`: `P` changes by at most `igammaShapeSlope a a' |a - a'| +
  max (x ^ (a' - 1)) (x' ^ (a' - 1)) / Γ a' |x - x'|` between `(a, x)` and `(a', x')` with
  positive entries, which is how the errors of its arguments are propagated, and `Q` changes by
  as much (`abs_igammac_sub_igammac_le`). The first slope is uniform in `x`
  (`abs_igamma_sub_igamma_left_le`), from `abs_Gamma_sub_Gamma_le` and the same bound for the
  incomplete integral.
-/

@[expose] public section

open Real MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace FloatLib.Numerics

/-- The regularized lower incomplete gamma function
`P (a, x) = (∫₀ˣ t ^ (a - 1) exp (-t) dt) / Γ a`, with Mathlib's `Real.Gamma`. -/
def igamma (a x : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..x, t ^ (a - 1) * exp (-t)) / Real.Gamma a

/-- The regularized upper incomplete gamma function `Q (a, x) = 1 - P (a, x)`. -/
def igammac (a x : ℝ) : ℝ :=
  1 - igamma a x

/-- `P (a, 0) = 0`. -/
@[simp] theorem igamma_zero (a : ℝ) : igamma a 0 = 0 := by
  rw [igamma, intervalIntegral.integral_same, zero_div]

/-- The integrand of the gamma function is interval integrable from zero, for `0 < a`. -/
private theorem intervalIntegrable_integrand {a : ℝ} (ha : 0 < a) (x y : ℝ) (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * exp (-t)) volume x y := by
  have hzero : ∀ z : ℝ, 0 ≤ z →
      IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * exp (-t)) volume 0 z := fun z _ =>
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn (by fun_prop)
  exact (hzero x hx).symm.trans (hzero y hy)

/-- The integral of the integrand over an interval of positive length in `[0, ∞)` is
positive. -/
private theorem integral_integrand_pos {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hxy : x < y) :
    0 < ∫ t in x..y, t ^ (a - 1) * exp (-t) :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_integrand ha x y hx (hx.trans hxy.le))
    (fun _ ht => mul_pos (Real.rpow_pos_of_pos (lt_of_le_of_lt hx ht.1) _) (Real.exp_pos _)) hxy

/-- `0 ≤ P (a, x)` for `0 < a` and `0 ≤ x`. -/
theorem igamma_nonneg {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) : 0 ≤ igamma a x := by
  refine div_nonneg (intervalIntegral.integral_nonneg hx fun t ht => ?_)
    (Real.Gamma_pos_of_pos ha).le
  exact mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.exp_pos _).le

/-- `0 < P (a, x)` for `0 < a` and `0 < x`. -/
theorem igamma_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : 0 < igamma a x :=
  div_pos (integral_integrand_pos ha le_rfl hx) (Real.Gamma_pos_of_pos ha)

/-- `P (a, x) ≤ 1` for `0 < a` and `0 ≤ x`: the integral over `[0, x]` is a part of Euler's
integral. -/
theorem igamma_le_one {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) : igamma a x ≤ 1 := by
  have hgamma := Real.Gamma_pos_of_pos ha
  have hintegrable := Real.GammaIntegral_convergent ha
  have horder : (fun t : ℝ => t ^ (a - 1) * exp (-t)) = fun t => exp (-t) * t ^ (a - 1) := by
    funext t
    ring
  rw [igamma, div_le_one hgamma, Real.Gamma_eq_integral ha, horder,
    intervalIntegral.integral_of_le hx]
  refine setIntegral_mono_set hintegrable ?_
    (Eventually.of_forall fun _ ht => Ioc_subset_Ioi_self ht)
  exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht =>
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt ht) _))

/-- `P (a, x) < 1` for `0 < a` and `0 ≤ x`. -/
theorem igamma_lt_one {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) : igamma a x < 1 := by
  have hgamma := Real.Gamma_pos_of_pos ha
  have hnext := igamma_le_one ha (show (0 : ℝ) ≤ x + 1 by linarith)
  have hstep := integral_integrand_pos ha hx (lt_add_one x)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_integrand ha 0 x le_rfl hx)
    (intervalIntegrable_integrand ha x (x + 1) hx (by linarith))
  have hlt : igamma a x < igamma a (x + 1) := by
    rw [igamma, igamma, div_lt_div_iff_of_pos_right hgamma]
    linarith
  linarith

/-- **The density of the gamma distribution.** For `0 < a` and `0 < x`, `fun t => igamma a t`
has the derivative `x ^ (a - 1) exp (-x) / Γ a` at `x`. -/
theorem hasDerivAt_igamma_right {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => igamma a t) (x ^ (a - 1) * exp (-x) / Real.Gamma a) x := by
  have hcontinuousOn : ContinuousOn (fun t : ℝ => t ^ (a - 1) * exp (-t)) (Ioi 0) :=
    ContinuousOn.mul (fun t ht => (Real.continuousAt_rpow_const t (a - 1)
      (Or.inl (ne_of_gt ht))).continuousWithinAt) (by fun_prop)
  exact (intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_integrand ha 0 x le_rfl hx.le)
    (hcontinuousOn.stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (hcontinuousOn.continuousAt (Ioi_mem_nhds hx))).div_const (Real.Gamma a)

/-- `0 < Q (a, x)` for `0 < a` and `0 ≤ x`. -/
theorem igammac_pos {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) : 0 < igammac a x :=
  sub_pos.mpr (igamma_lt_one ha hx)

/-- `Q (a, x) ≤ 1` for `0 < a` and `0 ≤ x`. -/
theorem igammac_le_one {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) : igammac a x ≤ 1 := by
  unfold igammac
  linarith [igamma_nonneg ha hx]

/-- The terms of the hypergeometric series with `m` upper parameters `a > 0` and `m` lower
parameters `a + 1`, at rational `a` and `w`: the product of its first `k` term ratios is
`w ^ k a ^ m / (k ! (a + k) ^ m)`. -/
theorem prod_hypergeometricRatio_replicate {a : ℚ} (ha : 0 < a) (m : ℕ) (w : ℚ) (k : ℕ) :
    ∏ j ∈ Finset.range k,
        hypergeometricRatio (List.replicate m a) (List.replicate m (a + 1)) w j =
      w ^ k * a ^ m / ((k.factorial : ℚ) * (a + (k : ℚ)) ^ m) := by
  induction k with
  | zero => simp [ha.ne']
  | succ k ih =>
      have : (0 : ℚ) < (k.factorial : ℚ) := by positivity
      have : (0 : ℚ) < a + (k : ℚ) := by positivity
      have : (0 : ℚ) < a + 1 + (k : ℚ) := by positivity
      rw [Finset.prod_range_succ, ih, hypergeometricRatio_def, Nat.factorial_succ]
      simp only [List.map_replicate, List.prod_replicate]
      push_cast
      field_simp
      ring

/-- The terms of `₁F₁ (a; a + 1; w)` at rational `a > 0` and `w`: the product of its first `k`
term ratios is `w ^ k a / (k ! (a + k))`. -/
theorem prod_hypergeometricRatio_succ {a : ℚ} (ha : 0 < a) (w : ℚ) (k : ℕ) :
    ∏ j ∈ Finset.range k, hypergeometricRatio [a] [a + 1] w j =
      w ^ k * a / ((k.factorial : ℚ) * (a + (k : ℚ))) := by
  simpa using prod_hypergeometricRatio_replicate ha 1 w k

/--
**The series of the lower incomplete gamma function.** For real `0 < a` and `0 ≤ x`,
`∫₀ˣ t ^ (a - 1) exp (-t) dt = ∑ x ^ a (-x) ^ k / (k ! (a + k))`
([DLMF 8.7.1](https://dlmf.nist.gov/8.7.E1)).
-/
theorem hasSum_integral_rpow_mul_exp_neg {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    HasSum (fun k : ℕ => x ^ a * ((-x) ^ k / ((k.factorial : ℝ) * (a + k))))
      (∫ t in (0 : ℝ)..x, t ^ (a - 1) * exp (-t)) := by
  have hpower : (0 : ℝ) ≤ x ^ a := Real.rpow_nonneg hx _
  have hterm : ∀ k : ℕ, x ^ a * (x ^ k / ((k.factorial : ℝ) * (a + k))) ≤
      x ^ a / a * (x ^ k / (k.factorial : ℝ)) := fun k => by
    have hfactorial : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have hshift : a ≤ a + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc x ^ a * (x ^ k / ((k.factorial : ℝ) * (a + k)))
        ≤ x ^ a * (x ^ k / ((k.factorial : ℝ) * a)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hshift hfactorial.le)) hpower
      _ = x ^ a / a * (x ^ k / (k.factorial : ℝ)) := by field_simp
  have hsummable :
      Summable fun k : ℕ => x ^ a * ((-x) ^ k / ((k.factorial : ℝ) * (a + k))) := by
    refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial x).mul_left (x ^ a / a))
      fun k => ?_
    have hpositive : (0 : ℝ) < (k.factorial : ℝ) * (a + k) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpower, abs_div, abs_pow, abs_neg,
      abs_of_nonneg hx, abs_of_pos hpositive]
    exact hterm k
  have hbound : Tendsto (fun n : ℕ => x ^ a * (x ^ n / ((n.factorial : ℝ) * (a + n)))) atTop
      (𝓝 0) := by
    have hbase := (FloorSemiring.tendsto_pow_div_factorial_atTop x).const_mul (x ^ a / a)
    rw [mul_zero] at hbase
    exact squeeze_zero (fun n => by positivity) hterm hbase
  rw [hsummable.hasSum_iff_tendsto_nat, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hbound
  rw [Real.dist_eq, ← Finset.mul_sum, abs_sub_comm]
  exact abs_integral_rpow_mul_exp_neg_sub_sum_le ha hx n

/--
**The lower incomplete gamma function by its hypergeometric series.** For rational `a > 0` and
`x ≥ 0`, `∫₀ˣ t ^ (a - 1) exp (-t) dt = x ^ a / a * ₁F₁ (a; a + 1; -x)`.
-/
theorem integral_rpow_mul_exp_neg_eq_hypergeometric {a x : ℚ} (ha : 0 < a) (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..(x : ℝ), t ^ ((a : ℝ) - 1) * exp (-t) =
      (x : ℝ) ^ (a : ℝ) / (a : ℝ) * hypergeometric [a] [a + 1] ((-x : ℚ) : ℝ) := by
  have hreal : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hxreal : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hlower : ∀ q ∈ [a + 1], ∀ m : ℕ, q ≠ -(m : ℚ) := by
    intro q hq m h
    rw [List.mem_singleton] at hq
    subst hq
    linarith [Nat.cast_nonneg (α := ℚ) m]
  have hscaled := (hasSum_hypergeometric (a := [a]) (b := [a + 1]) (by simp) hlower
    (-x)).mul_left ((x : ℝ) ^ (a : ℝ) / (a : ℝ))
  refine (hasSum_integral_rpow_mul_exp_neg hreal hxreal).unique (hscaled.congr_fun fun k => ?_)
  have : (0 : ℝ) < (a : ℝ) + (k : ℝ) := by positivity
  have : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  rw [prod_hypergeometricRatio_succ ha]
  push_cast
  field_simp

/--
**`P (a, x)` in the form that is evaluated.** For rational `a > 0` and `x > 0`,
`P (a, x) = exp (a log x - lgamma (a + 1)) * ₁F₁ (a; a + 1; -x)`.
-/
theorem igamma_eq_exp_mul {a x : ℚ} (ha : 0 < a) (hx : 0 < x) :
    igamma (a : ℝ) (x : ℝ) =
      exp ((a : ℝ) * Real.log (x : ℝ) - lgamma ((a : ℝ) + 1)) *
        hypergeometric [a] [a + 1] ((-x : ℚ) : ℝ) := by
  have hreal : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hxreal : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have : 0 < Real.Gamma (a : ℝ) := Real.Gamma_pos_of_pos hreal
  have hnext : Real.Gamma ((a : ℝ) + 1) = (a : ℝ) * Real.Gamma (a : ℝ) :=
    Real.Gamma_add_one hreal.ne'
  have hpower : exp ((a : ℝ) * Real.log (x : ℝ)) = (x : ℝ) ^ (a : ℝ) := by
    rw [Real.rpow_def_of_pos hxreal, mul_comm]
  rw [igamma, integral_rpow_mul_exp_neg_eq_hypergeometric ha hx.le, Real.exp_sub, hpower, lgamma,
    Real.exp_log (by rw [hnext]; positivity), hnext]
  field_simp

/-- The integral of the integrand over `[0, x]` is at most `Γ a`. -/
private theorem integral_integrand_le_Gamma {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, t ^ (a - 1) * exp (-t) ≤ Real.Gamma a := by
  have h := igamma_le_one ha hx
  rwa [igamma, div_le_one (Real.Gamma_pos_of_pos ha)] at h

/-- The integral of the integrand over `[0, x]` changes slowly in `a`. -/
private theorem abs_integral_integrand_sub_le {a a' x : ℝ} (ha : 0 < a) (ha' : 0 < a')
    (hx : 0 ≤ x) :
    |(∫ t in (0 : ℝ)..x, t ^ (a - 1) * exp (-t)) - ∫ t in (0 : ℝ)..x, t ^ (a' - 1) * exp (-t)| ≤
      |a - a'| * (2 / min a a') *
        (Real.Gamma (min a a' / 2) + Real.Gamma (max a a' + min a a' / 2)) := by
  have hm : 0 < min a a' := lt_min ha ha'
  have hM : min a a' ≤ max a a' := min_le_max
  have h := abs_integral_rpow_mul_sub_le (μ := volume.restrict (Ioc 0 x))
    (w := fun t : ℝ => exp (-t)) ha ha'
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ht.1))
    (Eventually.of_forall fun t => (exp_pos _).le)
    (fun c hc => (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp
      (intervalIntegrable_integrand hc 0 x le_rfl hx))
  simp only [← intervalIntegral.integral_of_le hx] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add
    (integral_integrand_le_Gamma (by linarith) hx)
    (integral_integrand_le_Gamma (by linarith) hx)) (by positivity))

/-- The gamma function changes slowly on the positive reals:
`|Γ a - Γ a'| ≤ |a - a'| (2 / m) (Γ (m / 2) + Γ (M + m / 2))` for the smaller `m` and the larger
`M` of `a` and `a'`. -/
theorem abs_Gamma_sub_Gamma_le {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') :
    |Real.Gamma a - Real.Gamma a'| ≤
      |a - a'| * (2 / min a a') *
        (Real.Gamma (min a a' / 2) + Real.Gamma (max a a' + min a a' / 2)) := by
  have hm : 0 < min a a' := lt_min ha ha'
  have hM : min a a' ≤ max a a' := min_le_max
  have hgamma : ∀ c : ℝ, 0 < c →
      Real.Gamma c = ∫ t in Ioi (0 : ℝ), t ^ (c - 1) * exp (-t) := fun c hc => by
    rw [Real.Gamma_eq_integral hc]
    exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)
  have h := abs_integral_rpow_mul_sub_le (μ := volume.restrict (Ioi 0))
    (w := fun t : ℝ => exp (-t)) ha ha'
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ht))
    (Eventually.of_forall fun t => (exp_pos _).le)
    (fun c hc => (Real.GammaIntegral_convergent hc).congr_fun (fun t _ => mul_comm _ _)
      measurableSet_Ioi)
  rwa [← hgamma a ha, ← hgamma a' ha', ← hgamma _ (by linarith), ← hgamma _ (by linarith)] at h

/-- A bound of the change of `P (a, x)` per unit of its first argument between `a` and `a'`,
for every `x` (`abs_igamma_sub_igamma_left_le`):
`4 / m (Γ (m / 2) + Γ (M + m / 2)) / Γ a` for the smaller `m` and the larger `M` of the two. -/
def igammaShapeSlope (a a' : ℝ) : ℝ :=
  4 / min a a' * (Real.Gamma (min a a' / 2) + Real.Gamma (max a a' + min a a' / 2)) /
    Real.Gamma a

/-- The bound is not negative at positive arguments. -/
theorem igammaShapeSlope_nonneg {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') :
    0 ≤ igammaShapeSlope a a' := by
  have hm : 0 < min a a' := lt_min ha ha'
  have hM : min a a' ≤ max a a' := min_le_max
  have : 0 < Real.Gamma (min a a' / 2) := Real.Gamma_pos_of_pos (by linarith)
  have : 0 < Real.Gamma (max a a' + min a a' / 2) := Real.Gamma_pos_of_pos (by linarith)
  have : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  rw [igammaShapeSlope]
  positivity

/--
**`P (a, x)` changes slowly in its first argument.** For positive `a` and `a'` and `0 ≤ x`,
`|P (a, x) - P (a', x)| ≤ igammaShapeSlope a a' * |a - a'|`, uniformly in `x`.
-/
theorem abs_igamma_sub_igamma_left_le {a a' x : ℝ} (ha : 0 < a) (ha' : 0 < a') (hx : 0 ≤ x) :
    |igamma a x - igamma a' x| ≤ igammaShapeSlope a a' * |a - a'| := by
  have hgamma := Real.Gamma_pos_of_pos ha
  have hnumerator := abs_integral_integrand_sub_le ha ha' hx
  have hdenominator := abs_Gamma_sub_Gamma_le ha ha'
  refine (abs_div_sub_div_le_of_le_one (u := ∫ t in (0 : ℝ)..x, t ^ (a - 1) * exp (-t)) hgamma
    (Real.Gamma_pos_of_pos ha').ne' (igamma_nonneg ha' hx) (igamma_le_one ha' hx)).trans ?_
  rw [igammaShapeSlope, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hgamma]
  calc _ ≤ |a - a'| * (2 / min a a') *
          (Real.Gamma (min a a' / 2) + Real.Gamma (max a a' + min a a' / 2)) +
        |a - a'| * (2 / min a a') *
          (Real.Gamma (min a a' / 2) + Real.Gamma (max a a' + min a a' / 2)) :=
        add_le_add hnumerator hdenominator
    _ = 4 / min a a' *
          (Real.Gamma (min a a' / 2) + Real.Gamma (max a a' + min a a' / 2)) *
            |a - a'| := by ring

/--
**`P (a, x)` changes slowly in its second argument.** For `0 < a` and positive `x` and `x'`,
`|P (a, x) - P (a, x')| ≤ max (x ^ (a - 1)) (x' ^ (a - 1)) / Γ a * |x - x'|`: the density of the
gamma distribution is at most `t ^ (a - 1) / Γ a`.
-/
theorem abs_igamma_sub_igamma_right_le {a x x' : ℝ} (ha : 0 < a) (hx : 0 < x) (hx' : 0 < x') :
    |igamma a x - igamma a x'| ≤
      max (x ^ (a - 1)) (x' ^ (a - 1)) / Real.Gamma a * |x - x'| := by
  have hgamma := Real.Gamma_pos_of_pos ha
  have hlow : 0 < min x x' := lt_min hx hx'
  have hbound : ∀ t ∈ Icc (min x x') (max x x'), |deriv (fun t : ℝ => igamma a t) t| ≤
      max (x ^ (a - 1)) (x' ^ (a - 1)) / Real.Gamma a := by
    intro t ht
    have htpos : 0 < t := hlow.trans_le ht.1
    rw [(hasDerivAt_igamma_right ha htpos).deriv, abs_div, abs_of_pos hgamma, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos htpos _), abs_of_pos (exp_pos _)]
    refine div_le_div_of_nonneg_right ?_ hgamma.le
    have hexp : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have hpow := rpow_le_max_of_mem_Icc hlow ht (a - 1)
    have hends : max (min x x' ^ (a - 1)) (max x x' ^ (a - 1)) =
        max (x ^ (a - 1)) (x' ^ (a - 1)) := by
      rcases le_total x x' with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, max_comm]
    rw [hends] at hpow
    calc t ^ (a - 1) * exp (-t) ≤ t ^ (a - 1) * 1 :=
          mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg htpos.le _)
      _ ≤ max (x ^ (a - 1)) (x' ^ (a - 1)) := by rwa [mul_one]
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (s := Icc (min x x') (max x x')) (f := fun t : ℝ => igamma a t)
    (fun t ht => (hasDerivAt_igamma_right ha (hlow.trans_le ht.1)).differentiableAt)
    (fun t ht => by simpa only [Real.norm_eq_abs] using hbound t ht) (convex_Icc _ _)
    (mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩)
    (mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩)
  simpa only [Real.norm_eq_abs] using h

/--
**`P (a, x)` changes slowly in both arguments.** For positive `a`, `a'`, `x` and `x'`,
`|P (a, x) - P (a', x')| ≤ igammaShapeSlope a a' |a - a'| +
  max (x ^ (a' - 1)) (x' ^ (a' - 1)) / Γ a' * |x - x'|`.
-/
theorem abs_igamma_sub_igamma_le {a a' x x' : ℝ} (ha : 0 < a) (ha' : 0 < a') (hx : 0 < x)
    (hx' : 0 < x') :
    |igamma a x - igamma a' x'| ≤ igammaShapeSlope a a' * |a - a'| +
      max (x ^ (a' - 1)) (x' ^ (a' - 1)) / Real.Gamma a' * |x - x'| :=
  (abs_sub_le (igamma a x) (igamma a' x) (igamma a' x')).trans
    (add_le_add (abs_igamma_sub_igamma_left_le ha ha' hx.le)
      (abs_igamma_sub_igamma_right_le ha' hx hx'))

/-- `Q (a, x)` changes as `P (a, x)` does. -/
theorem abs_igammac_sub_igammac_le {a a' x x' : ℝ} (ha : 0 < a) (ha' : 0 < a') (hx : 0 < x)
    (hx' : 0 < x') :
    |igammac a x - igammac a' x'| ≤ igammaShapeSlope a a' * |a - a'| +
      max (x ^ (a' - 1)) (x' ^ (a' - 1)) / Real.Gamma a' * |x - x'| := by
  rw [igammac, igammac, show 1 - igamma a x - (1 - igamma a' x') =
    -(igamma a x - igamma a' x') by ring, abs_neg]
  exact abs_igamma_sub_igamma_le ha ha' hx hx'

end FloatLib.Numerics
