/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.SpecialFunctions.Ndtr

/-!
# The inverse of the normal distribution function

`Numerics.ndtri` is the inverse of `Numerics.ndtr`: Mathlib's `Function.invFun` of it. The
normal distribution function is a strictly increasing bijection from the reals onto `(0, 1)`, so
for `0 < p < 1` the value `ndtri p` is the real `x` with `ndtr x = p`, the quantile of the
standard normal distribution. Outside `(0, 1)` the function has no meaning, and no statement
here is about it.

## Main statements

* `ndtr_ndtri`, `ndtri_ndtr`: the two functions are inverse to each other, on `(0, 1)` and on
  the reals.
* `ndtri_lt_iff`, `lt_ndtri_iff`, `ndtri_le_iff`, `le_ndtri_iff`: an inequality with `ndtri p`
  is the same inequality with `ndtr` on the other side. So `ndtri p` has the sign of
  `p - 1 / 2` (`ndtri_neg_iff`, `ndtri_pos_iff`, `ndtri_eq_zero_iff`), and
  `ndtri (1 - p) = -ndtri p` (`ndtri_one_sub`).
* `neg_natCast_le_ndtri`: `-b ≤ ndtri p` for a natural `b ≥ 2` and a natural `k` with
  `2 k ≤ b²` and `1 / 2 ^ k ≤ 2 p`, which brackets the value before a search.
* `abs_ndtri_sub_ndtri_le`: between two arguments of `(0, 1)` the function changes by at most
  `4 / m` times their distance, for the least `m` of `u`, `1 - u`, `v` and `1 - v`, which is how
  an error of the argument is propagated.
-/

@[expose] public section

open Real Filter Set ProbabilityTheory
open scoped Topology

noncomputable section

namespace FloatLib.Numerics

/-- The inverse of the normal distribution function: Mathlib's `Function.invFun` of
`Numerics.ndtr`. For `0 < p < 1` it is the real `x` with `ndtr x = p`. -/
def ndtri (p : ℝ) : ℝ :=
  Function.invFun ndtr p

/-- The normal distribution function takes every value strictly between `0` and `1`. -/
theorem exists_ndtr_eq {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : ∃ x, ndtr x = p := by
  have htop : Tendsto ndtr atTop (𝓝 1) := tendsto_cdf_atTop (gaussianReal 0 1)
  have hbot : Tendsto ndtr atBot (𝓝 0) := tendsto_cdf_atBot (gaussianReal 0 1)
  obtain ⟨b, hb⟩ := (htop.eventually (lt_mem_nhds h1)).exists
  obtain ⟨a, ha⟩ := (hbot.eventually (gt_mem_nhds h0)).exists
  exact mem_range_of_exists_le_of_exists_ge continuous_ndtr ⟨a, ha.le⟩ ⟨b, hb.le⟩

/-- `ndtr (ndtri p) = p` for `0 < p < 1`. -/
theorem ndtr_ndtri {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : ndtr (ndtri p) = p :=
  Function.invFun_eq (exists_ndtr_eq h0 h1)

/-- `ndtri (ndtr x) = x` at every real. -/
theorem ndtri_ndtr (x : ℝ) : ndtri (ndtr x) = x :=
  Function.leftInverse_invFun strictMono_ndtr.injective x

/-- `ndtri (1 / 2) = 0`. -/
theorem ndtri_half : ndtri (1 / 2) = 0 := by
  have h := ndtri_ndtr 0
  rwa [ndtr_zero] at h

/-- For `0 < p < 1`, `ndtri p < x` exactly when `p < ndtr x`. -/
theorem ndtri_lt_iff {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {x : ℝ} : ndtri p < x ↔ p < ndtr x := by
  have h := strictMono_ndtr.lt_iff_lt (a := ndtri p) (b := x)
  rw [ndtr_ndtri h0 h1] at h
  exact h.symm

/-- For `0 < p < 1`, `x < ndtri p` exactly when `ndtr x < p`. -/
theorem lt_ndtri_iff {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {x : ℝ} : x < ndtri p ↔ ndtr x < p := by
  have h := strictMono_ndtr.lt_iff_lt (a := x) (b := ndtri p)
  rw [ndtr_ndtri h0 h1] at h
  exact h.symm

/-- For `0 < p < 1`, `ndtri p ≤ x` exactly when `p ≤ ndtr x`. -/
theorem ndtri_le_iff {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {x : ℝ} : ndtri p ≤ x ↔ p ≤ ndtr x := by
  have h := strictMono_ndtr.le_iff_le (a := ndtri p) (b := x)
  rw [ndtr_ndtri h0 h1] at h
  exact h.symm

/-- For `0 < p < 1`, `x ≤ ndtri p` exactly when `ndtr x ≤ p`. -/
theorem le_ndtri_iff {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {x : ℝ} : x ≤ ndtri p ↔ ndtr x ≤ p := by
  have h := strictMono_ndtr.le_iff_le (a := x) (b := ndtri p)
  rw [ndtr_ndtri h0 h1] at h
  exact h.symm

/-- `ndtri (1 - p) = -ndtri p` for `0 < p < 1`. -/
theorem ndtri_one_sub {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : ndtri (1 - p) = -ndtri p := by
  have h := ndtri_ndtr (-ndtri p)
  rwa [ndtr_neg, ndtr_ndtri h0 h1] at h

/-- For `0 < p < 1`, `ndtri p` is negative exactly when `p < 1 / 2`. -/
theorem ndtri_neg_iff {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : ndtri p < 0 ↔ p < 1 / 2 := by
  rw [ndtri_lt_iff h0 h1, ndtr_zero]

/-- For `0 < p < 1`, `ndtri p` is positive exactly when `1 / 2 < p`. -/
theorem ndtri_pos_iff {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : 0 < ndtri p ↔ 1 / 2 < p := by
  rw [lt_ndtri_iff h0 h1, ndtr_zero]

/-- For `0 < p < 1`, `ndtri p` vanishes at `1 / 2` only. -/
theorem ndtri_eq_zero_iff {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : ndtri p = 0 ↔ p = 1 / 2 := by
  constructor
  · intro h
    have hvalue := ndtr_ndtri h0 h1
    rwa [h, ndtr_zero, eq_comm] at hvalue
  · rintro rfl
    exact ndtri_half

/-- For `0 < p < 1`, `-b ≤ ndtri p` for a natural `b ≥ 2` and a natural `k` with `2 k ≤ b²` and
`1 / 2 ^ k ≤ 2 p`: `ndtr (-b) ≤ 1 / 2 ^ (k + 1)`. -/
theorem neg_natCast_le_ndtri {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {b k : ℕ} (hb : 2 ≤ b)
    (hk : 2 * k ≤ b ^ 2) (h : (1 : ℝ) / 2 ^ k ≤ 2 * p) : -(b : ℝ) ≤ ndtri p := by
  rw [le_ndtri_iff h0 h1]
  have hreal : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hsquare : (2 : ℝ) * k ≤ (-(b : ℝ)) ^ 2 := by
    rw [neg_sq]
    exact_mod_cast hk
  have htail := ndtr_le_one_div_two_pow (x := -(b : ℝ)) (by linarith) hsquare
  have hhalf : (1 : ℝ) / 2 ^ (k + 1) = 1 / 2 ^ k / 2 := by
    rw [pow_succ]
    field_simp
  linarith

/-- The normal distribution function has the density `exp (-x² / 2) / √(2 π)` as its
derivative. -/
theorem hasDerivAt_ndtr (x : ℝ) : HasDerivAt ndtr (exp (-x ^ 2 / 2) / √(2 * π)) x := by
  have : 0 < √2 := Real.sqrt_pos.mpr two_pos
  have : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hinner : HasDerivAt (fun t : ℝ => t / √2) (1 / √2) x := (hasDerivAt_id x).div_const _
  have h := (((hasDerivAt_erf (x / √2)).comp x hinner).const_add 1).div_const 2
  have hfunction : ndtr = fun t => (1 + erf (t / √2)) / 2 := funext ndtr_eq_erf
  have hvalue : 2 / √π * exp (-(x / √2) ^ 2) * (1 / √2) / 2 = exp (-x ^ 2 / 2) / √(2 * π) := by
    rw [Real.sqrt_mul (by norm_num) π, div_pow, Real.sq_sqrt (by norm_num)]
    have hexponent : -(x ^ 2 / 2) = -x ^ 2 / 2 := by ring
    rw [hexponent]
    field_simp
  rw [hfunction, ← hvalue]
  exact h

/-- The density is at least a quarter of the smaller of `ndtr x` and `1 - ndtr x`. -/
theorem min_ndtr_div_four_le (x : ℝ) :
    min (ndtr x) (1 - ndtr x) / 4 ≤ exp (-x ^ 2 / 2) / √(2 * π) := by
  have hroot : √(2 * π) ≤ 13 / 5 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    nlinarith [Real.pi_lt_d2]
  have hpositive : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hlower : ∀ t : ℝ, t ≤ 0 → ndtr t / 4 ≤ exp (-t ^ 2 / 2) / √(2 * π) := by
    intro t ht
    rw [le_div_iff₀ hpositive]
    have hexp := Real.exp_pos (-t ^ 2 / 2)
    rcases le_total t (-√2) with htail | hmiddle
    · have hbound := ndtr_le_exp htail
      nlinarith [ndtr_pos t]
    · have hhalf : ndtr t ≤ 1 / 2 := by
        have h := strictMono_ndtr.monotone ht
        rwa [ndtr_zero] at h
      have hsquare : t ^ 2 ≤ 2 := by
        have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
        nlinarith [Real.sqrt_nonneg 2]
      have hthird : (1 : ℝ) / 3 ≤ exp (-t ^ 2 / 2) := by
        have h3 : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        calc (1 : ℝ) / 3 ≤ (exp 1)⁻¹ := by
              rw [one_div]
              exact inv_anti₀ (Real.exp_pos 1) h3
          _ = exp (-1) := (Real.exp_neg 1).symm
          _ ≤ exp (-t ^ 2 / 2) := Real.exp_le_exp.mpr (by linarith)
      nlinarith [ndtr_pos t]
  rcases le_total x 0 with hx | hx
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans (hlower x hx)
  · have h := hlower (-x) (by linarith)
    rw [ndtr_neg, neg_sq] at h
    exact (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans h

/--
**The inverse of the normal distribution function changes slowly away from `0` and `1`.**
Between two arguments `u` and `v` of `(0, 1)` it changes by at most `4 / m` times their
distance, for the least `m` of `u`, `1 - u`, `v` and `1 - v`: between the two values the density
is at least `m / 4`.
-/
theorem abs_ndtri_sub_ndtri_le {u v : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v)
    (hv1 : v < 1) :
    |ndtri u - ndtri v| ≤ 4 / min (min u (1 - u)) (min v (1 - v)) * |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · have h := this hv0 hv1 hu0 hu1 (le_of_not_ge huv)
    rwa [abs_sub_comm, min_comm, abs_sub_comm v u] at h
  have horder : ndtri u ≤ ndtri v :=
    (ndtri_le_iff hu0 hu1).mpr (by rw [ndtr_ndtri hv0 hv1]; exact huv)
  have hleast : 0 < min (min u (1 - u)) (min v (1 - v)) :=
    lt_min (lt_min hu0 (by linarith)) (lt_min hv0 (by linarith))
  have hdensity : ∀ t ∈ Icc (ndtri u) (ndtri v),
      min (min u (1 - u)) (min v (1 - v)) / 4 ≤ exp (-t ^ 2 / 2) / √(2 * π) := by
    intro t ht
    have hpositive : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
    have hsquare : t ^ 2 ≤ max ((ndtri u) ^ 2) ((ndtri v) ^ 2) := by
      rcases le_total 0 t with h | h
      · exact le_max_of_le_right (by nlinarith [ht.2])
      · exact le_max_of_le_left (by nlinarith [ht.1])
    rcases max_cases ((ndtri u) ^ 2) ((ndtri v) ^ 2) with ⟨hmax, -⟩ | ⟨hmax, -⟩
    · rw [hmax] at hsquare
      have h := min_ndtr_div_four_le (ndtri u)
      rw [ndtr_ndtri hu0 hu1] at h
      have hexp : exp (-(ndtri u) ^ 2 / 2) ≤ exp (-t ^ 2 / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      calc min (min u (1 - u)) (min v (1 - v)) / 4 ≤ min u (1 - u) / 4 :=
            div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        _ ≤ exp (-(ndtri u) ^ 2 / 2) / √(2 * π) := h
        _ ≤ exp (-t ^ 2 / 2) / √(2 * π) := div_le_div_of_nonneg_right hexp hpositive.le
    · rw [hmax] at hsquare
      have h := min_ndtr_div_four_le (ndtri v)
      rw [ndtr_ndtri hv0 hv1] at h
      have hexp : exp (-(ndtri v) ^ 2 / 2) ≤ exp (-t ^ 2 / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      calc min (min u (1 - u)) (min v (1 - v)) / 4 ≤ min v (1 - v) / 4 :=
            div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        _ ≤ exp (-(ndtri v) ^ 2 / 2) / √(2 * π) := h
        _ ≤ exp (-t ^ 2 / 2) / √(2 * π) := div_le_div_of_nonneg_right hexp hpositive.le
  have hslope := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (ndtri u) (ndtri v))
    continuous_ndtr.continuousOn
    (fun t _ => (hasDerivAt_ndtr t).differentiableAt.differentiableWithinAt)
    (C := min (min u (1 - u)) (min v (1 - v)) / 4)
    (fun t ht => by
      rw [(hasDerivAt_ndtr t).deriv]
      exact hdensity t (interior_subset ht))
    (ndtri u) ⟨le_rfl, horder⟩ (ndtri v) ⟨horder, le_rfl⟩ horder
  rw [ndtr_ndtri hu0 hu1, ndtr_ndtri hv0 hv1] at hslope
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr horder), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr huv), div_mul_eq_mul_div, le_div_iff₀ hleast]
  linarith

end FloatLib.Numerics
