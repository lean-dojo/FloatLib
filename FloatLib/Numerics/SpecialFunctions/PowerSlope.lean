/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# How a real power changes with its base and with its exponent

Two bounds from the mean value theorem, for positive bases. They carry a perturbation of a
parameter through a sum or an integral of powers, term by term.

* `abs_rpow_sub_rpow_base_le`: `|a ^ y - x ^ y| ≤ |y| max (a ^ (y - 1)) (x ^ (y - 1)) |a - x|`.
* `abs_rpow_sub_rpow_exponent_le`: for exponents `u` and `v` in `[lo, hi]` and every `ε > 0`,
  `|t ^ u - t ^ v| ≤ |u - v| / ε * (t ^ (lo - ε) + t ^ (hi + ε))`. The logarithmic factor of
  the derivative is bounded by a power, so the bound is again a sum of powers of `t`: the first
  one is for `t ≤ 1` and the second for `1 ≤ t`.
* `abs_integral_rpow_mul_sub_le`: so, for positive `a` and `a'`, a measure on the positive reals
  and a nonnegative weight `w` with `t ^ (c - 1) w t` integrable for every `c > 0`, the integral
  of `t ^ (a - 1) w t` changes with `a` by at most `|a - a'| (2 / m)` times the sum of the
  integrals at `m / 2` and `M + m / 2`, for the smaller `m` and the larger `M` of `a` and `a'`.
  The incomplete gamma and beta integrals and the gamma and beta functions are such integrals.
* `abs_div_sub_div_le_of_le_one`: a quotient `u / v` with `0 < v` differs from a quotient
  `u' / v'` in `[0, 1]` by at most `(|u - u'| + |v - v'|) / v`. It carries the bound of such an
  integral and of its normalizer to the regularized function.
-/

public section

namespace FloatLib.Numerics

/-- **A power changes with its base by its derivative at an end.** For positive `a` and `x`,
`|a ^ y - x ^ y| ≤ |y| max (a ^ (y - 1)) (x ^ (y - 1)) |a - x|`. -/
theorem abs_rpow_sub_rpow_base_le {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (y : ℝ) :
    |a ^ y - x ^ y| ≤ |y| * max (a ^ (y - 1)) (x ^ (y - 1)) * |a - x| := by
  wlog hax : a ≤ x generalizing a x
  · have h := this hx ha (le_of_not_ge hax)
    rwa [abs_sub_comm, max_comm, abs_sub_comm x a] at h
  have hbound : ∀ t ∈ Set.Icc a x, |deriv (fun t : ℝ => t ^ y) t| ≤
      |y| * max (a ^ (y - 1)) (x ^ (y - 1)) := by
    intro t ht
    have htpos : 0 < t := ha.trans_le ht.1
    rw [(Real.hasDerivAt_rpow_const (Or.inl htpos.ne')).deriv, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos htpos _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg y)
    rcases le_total 0 (y - 1) with h | h
    · exact (Real.rpow_le_rpow htpos.le ht.2 h).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos ha ht.1 h).trans (le_max_left _ _)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := Set.Icc a x)
    (f := fun t : ℝ => t ^ y)
    (fun t ht => (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le ht.1).ne')).differentiableAt)
    (fun t ht => by simpa only [Real.norm_eq_abs] using hbound t ht) (convex_Icc _ _)
    (Set.right_mem_Icc.mpr hax) (Set.left_mem_Icc.mpr hax)
  simpa only [Real.norm_eq_abs] using h

/--
**A power changes with its exponent by a sum of two powers.** For `0 < t`, exponents `u` and
`v` in `[lo, hi]` and `0 < ε`,
`|t ^ u - t ^ v| ≤ |u - v| / ε * (t ^ (lo - ε) + t ^ (hi + ε))`.
-/
theorem abs_rpow_sub_rpow_exponent_le {t : ℝ} (ht : 0 < t) {u v lo hi ε : ℝ} (hε : 0 < ε)
    (hu : lo ≤ u ∧ u ≤ hi) (hv : lo ≤ v ∧ v ≤ hi) :
    |t ^ u - t ^ v| ≤ |u - v| / ε * (t ^ (lo - ε) + t ^ (hi + ε)) := by
  have hderiv : ∀ w : ℝ, HasDerivAt (fun w : ℝ => t ^ w) (t ^ w * Real.log t) w := fun w =>
    (Real.hasStrictDerivAt_const_rpow ht w).hasDerivAt
  have hlow := Real.rpow_pos_of_pos ht (lo - ε)
  have hhigh := Real.rpow_pos_of_pos ht (hi + ε)
  have hbound : ∀ w ∈ Set.Icc (min u v) (max u v), |deriv (fun w : ℝ => t ^ w) w| ≤
      (t ^ (lo - ε) + t ^ (hi + ε)) / ε := by
    intro w hw
    have hwlo : lo ≤ w := (le_min hu.1 hv.1).trans hw.1
    have hwhi : w ≤ hi := hw.2.trans (max_le hu.2 hv.2)
    rw [(hderiv w).deriv, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht w)]
    rcases le_total t 1 with h1 | h1
    · have hpow : t ^ w ≤ t ^ lo := Real.rpow_le_rpow_of_exponent_ge ht h1 hwlo
      have hlog : |Real.log t| ≤ t ^ (-ε) / ε := by
        have h := Real.log_le_rpow_div (inv_nonneg.mpr ht.le) hε
        rwa [Real.log_inv, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le,
          ← abs_of_nonpos (Real.log_nonpos ht.le h1)] at h
      calc t ^ w * |Real.log t| ≤ t ^ lo * (t ^ (-ε) / ε) :=
            mul_le_mul hpow hlog (abs_nonneg _) (Real.rpow_nonneg ht.le _)
        _ = t ^ (lo - ε) / ε := by
            rw [← mul_div_assoc, ← Real.rpow_add ht, sub_eq_add_neg]
        _ ≤ (t ^ (lo - ε) + t ^ (hi + ε)) / ε :=
            div_le_div_of_nonneg_right (by linarith) hε.le
    · have hpow : t ^ w ≤ t ^ hi := Real.rpow_le_rpow_of_exponent_le h1 hwhi
      have hlog : |Real.log t| ≤ t ^ ε / ε := by
        rw [abs_of_nonneg (Real.log_nonneg h1)]
        exact Real.log_le_rpow_div ht.le hε
      calc t ^ w * |Real.log t| ≤ t ^ hi * (t ^ ε / ε) :=
            mul_le_mul hpow hlog (abs_nonneg _) (Real.rpow_nonneg ht.le _)
        _ = t ^ (hi + ε) / ε := by rw [← mul_div_assoc, ← Real.rpow_add ht]
        _ ≤ (t ^ (lo - ε) + t ^ (hi + ε)) / ε :=
            div_le_div_of_nonneg_right (by linarith) hε.le
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (s := Set.Icc (min u v) (max u v)) (f := fun w : ℝ => t ^ w)
    (fun w _ => (hderiv w).differentiableAt)
    (fun w hw => by simpa only [Real.norm_eq_abs] using hbound w hw) (convex_Icc _ _)
    (Set.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩)
    (Set.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  calc |t ^ u - t ^ v| ≤ (t ^ (lo - ε) + t ^ (hi + ε)) / ε * |u - v| := h
    _ = |u - v| / ε * (t ^ (lo - ε) + t ^ (hi + ε)) := by ring

/-- A power at a point of an interval of positive reals is at most the larger of the powers at
its ends. -/
theorem rpow_le_max_of_mem_Icc {lo hi t : ℝ} (hlo : 0 < lo) (ht : t ∈ Set.Icc lo hi) (y : ℝ) :
    t ^ y ≤ max (lo ^ y) (hi ^ y) := by
  rcases le_total 0 y with h | h
  · exact (Real.rpow_le_rpow (hlo.trans_le ht.1).le ht.2 h).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hlo ht.1 h).trans (le_max_left _ _)

open MeasureTheory in
/--
**An integral of `t ^ (a - 1) w t` changes slowly in `a`.** For a measure on the positive reals,
a nonnegative weight `w` and positive `a` and `a'` with the smaller `m` and the larger `M`,
where `t ^ (c - 1) w t` is integrable for every `c > 0`: the integrals at `a` and `a'` differ
by at most `|a - a'| (2 / m)` times the sum of the integrals at `m / 2` and `M + m / 2`.
-/
theorem abs_integral_rpow_mul_sub_le {μ : Measure ℝ} {w : ℝ → ℝ} {a a' : ℝ} (ha : 0 < a)
    (ha' : 0 < a') (hpos : ∀ᵐ t ∂μ, 0 < t) (hw : ∀ᵐ t ∂μ, 0 ≤ w t)
    (hint : ∀ c : ℝ, 0 < c → Integrable (fun t : ℝ => t ^ (c - 1) * w t) μ) :
    |(∫ t, t ^ (a - 1) * w t ∂μ) - ∫ t, t ^ (a' - 1) * w t ∂μ| ≤
      |a - a'| * (2 / min a a') *
        ((∫ t, t ^ (min a a' / 2 - 1) * w t ∂μ) +
          ∫ t, t ^ (max a a' + min a a' / 2 - 1) * w t ∂μ) := by
  have hm : 0 < min a a' := lt_min ha ha'
  have hM : min a a' ≤ max a a' := min_le_max
  have hlow := hint (min a a' / 2) (by linarith)
  have hhigh := hint (max a a' + min a a' / 2) (by linarith)
  rw [← integral_sub (hint a ha) (hint a' ha'), ← integral_add hlow hhigh,
    ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    ((hint a ha).sub (hint a' ha')).abs ((hlow.add hhigh).const_mul _) ?_)
  filter_upwards [hpos, hw] with t ht hwt
  have hpoint := abs_rpow_sub_rpow_exponent_le ht (ε := min a a' / 2) (by linarith)
    (u := a - 1) (v := a' - 1) (lo := min a a' - 1) (hi := max a a' - 1)
    ⟨by linarith [min_le_left a a'], by linarith [le_max_left a a']⟩
    ⟨by linarith [min_le_right a a'], by linarith [le_max_right a a']⟩
  rw [show a - 1 - (a' - 1) = a - a' by ring,
    show min a a' - 1 - min a a' / 2 = min a a' / 2 - 1 by ring,
    show max a a' - 1 + min a a' / 2 = max a a' + min a a' / 2 - 1 by ring] at hpoint
  calc |t ^ (a - 1) * w t - t ^ (a' - 1) * w t|
      = |t ^ (a - 1) - t ^ (a' - 1)| * w t := by rw [← sub_mul, abs_mul, abs_of_nonneg hwt]
    _ ≤ |a - a'| / (min a a' / 2) *
          (t ^ (min a a' / 2 - 1) + t ^ (max a a' + min a a' / 2 - 1)) * w t :=
        mul_le_mul_of_nonneg_right hpoint hwt
    _ = |a - a'| * (2 / min a a') *
          (t ^ (min a a' / 2 - 1) * w t + t ^ (max a a' + min a a' / 2 - 1) * w t) := by
        rw [div_div_eq_mul_div]
        ring

/-- **A normalized quantity changes by at most the changes of its numerator and of its
normalizer.** For `0 < v`, `v' ≠ 0` and `0 ≤ u' / v' ≤ 1`,
`|u / v - u' / v'| ≤ (|u - u'| + |v - v'|) / v`. -/
theorem abs_div_sub_div_le_of_le_one {u v u' v' : ℝ} (hv : 0 < v) (hv' : v' ≠ 0)
    (hnonneg : 0 ≤ u' / v') (hle : u' / v' ≤ 1) :
    |u / v - u' / v'| ≤ (|u - u'| + |v - v'|) / v := by
  have hv0 : v ≠ 0 := hv.ne'
  have hsplit : u / v - u' / v' = (u - u') / v + u' / v' * ((v' - v) / v) := by
    field_simp
    ring
  have hsecond : |u' / v' * ((v' - v) / v)| ≤ |v - v'| / v := by
    rw [abs_mul, abs_of_nonneg hnonneg, abs_div, abs_of_pos hv, abs_sub_comm]
    exact mul_le_of_le_one_left (by positivity) hle
  rw [hsplit, add_div]
  refine (abs_add_le _ _).trans (add_le_add ?_ hsecond)
  rw [abs_div, abs_of_pos hv]

end FloatLib.Numerics
