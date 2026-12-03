/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.SpecialFunctions.Erf
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The inverse error function

`Numerics.erfInv` is the inverse of `Numerics.erf`: Mathlib's `Function.invFun` of it. The error
function is a strictly increasing bijection from the reals onto `(-1, 1)`, so for `|y| < 1` the
value `erfInv y` is the real `x` with `erf x = y`. Outside `(-1, 1)` the function has no
meaning, and no statement here is about it.

## Main statements

* `erf_erfInv`, `erfInv_erf`: the two functions are inverse to each other, on `(-1, 1)` and on
  the reals.
* `erfInv_lt_iff`, `lt_erfInv_iff`, `erfInv_le_iff`, `le_erfInv_iff`: an inequality with
  `erfInv y` is the same inequality with `erf` on the other side. So `erfInv y` has the sign of
  `y` (`erfInv_pos_iff`, `erfInv_neg_iff`, `erfInv_eq_zero_iff`), and the function is odd
  (`erfInv_neg`).
* `mul_le_erfInv`, `erfInv_le_two_mul`, `erfInv_lt_of_exp_neg_sq_lt`, `erfInv_lt_natCast`: for
  `0 ≤ y < 1`, `7 / 8 * y ≤ erfInv y`, `erfInv y ≤ 2 y` when `y ≤ 1 / 4`, and `erfInv y < b` when
  `1 ≤ b` and `exp (-b²) < 1 - y`. These bracket the value before a search.
* `abs_erfInv_sub_erfInv_le`: between two arguments of `(-1, 1)` the function changes by at most
  `3 / (1 - max |u| |v|)` times their distance, which is how an error of the argument is
  propagated.
-/

@[expose] public section

open Real Filter Set
open scoped Topology

noncomputable section

namespace FloatLib.Numerics

/-- The inverse error function: Mathlib's `Function.invFun` of `Numerics.erf`. For `|y| < 1` it
is the real `x` with `erf x = y`. -/
def erfInv (y : ℝ) : ℝ :=
  Function.invFun erf y

/-- The error function is continuous. -/
theorem continuous_erf : Continuous erf :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_erf x).continuousAt

/-- The error function takes every value strictly between `-1` and `1`. -/
theorem exists_erf_eq {y : ℝ} (hy : |y| < 1) : ∃ x, erf x = y := by
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp hy
  obtain ⟨b, hb⟩ := (tendsto_erf_atTop.eventually (lt_mem_nhds hhigh)).exists
  obtain ⟨a, ha⟩ :=
    (tendsto_erf_atTop.eventually (lt_mem_nhds (show -y < 1 by linarith))).exists
  have hneg : erf (-a) < y := by
    rw [erf_neg]
    linarith
  exact mem_range_of_exists_le_of_exists_ge continuous_erf ⟨-a, hneg.le⟩ ⟨b, hb.le⟩

/-- `erf (erfInv y) = y` for `|y| < 1`. -/
theorem erf_erfInv {y : ℝ} (hy : |y| < 1) : erf (erfInv y) = y :=
  Function.invFun_eq (exists_erf_eq hy)

/-- `erfInv (erf x) = x` at every real. -/
theorem erfInv_erf (x : ℝ) : erfInv (erf x) = x :=
  Function.leftInverse_invFun strictMono_erf.injective x

/-- `erfInv 0 = 0`. -/
@[simp] theorem erfInv_zero : erfInv 0 = 0 := by
  have h := erfInv_erf 0
  rwa [erf_zero] at h

/-- For `|y| < 1`, `erfInv y < x` exactly when `y < erf x`. -/
theorem erfInv_lt_iff {y : ℝ} (hy : |y| < 1) {x : ℝ} : erfInv y < x ↔ y < erf x := by
  have h := strictMono_erf.lt_iff_lt (a := erfInv y) (b := x)
  rw [erf_erfInv hy] at h
  exact h.symm

/-- For `|y| < 1`, `x < erfInv y` exactly when `erf x < y`. -/
theorem lt_erfInv_iff {y : ℝ} (hy : |y| < 1) {x : ℝ} : x < erfInv y ↔ erf x < y := by
  have h := strictMono_erf.lt_iff_lt (a := x) (b := erfInv y)
  rw [erf_erfInv hy] at h
  exact h.symm

/-- For `|y| < 1`, `erfInv y ≤ x` exactly when `y ≤ erf x`. -/
theorem erfInv_le_iff {y : ℝ} (hy : |y| < 1) {x : ℝ} : erfInv y ≤ x ↔ y ≤ erf x := by
  have h := strictMono_erf.le_iff_le (a := erfInv y) (b := x)
  rw [erf_erfInv hy] at h
  exact h.symm

/-- For `|y| < 1`, `x ≤ erfInv y` exactly when `erf x ≤ y`. -/
theorem le_erfInv_iff {y : ℝ} (hy : |y| < 1) {x : ℝ} : x ≤ erfInv y ↔ erf x ≤ y := by
  have h := strictMono_erf.le_iff_le (a := x) (b := erfInv y)
  rw [erf_erfInv hy] at h
  exact h.symm

/-- The inverse error function is odd on `(-1, 1)`. -/
theorem erfInv_neg {y : ℝ} (hy : |y| < 1) : erfInv (-y) = -erfInv y := by
  have h := erfInv_erf (-erfInv y)
  rwa [erf_neg, erf_erfInv hy] at h

/-- For `|y| < 1`, `erfInv y` is negative exactly when `y` is. -/
theorem erfInv_neg_iff {y : ℝ} (hy : |y| < 1) : erfInv y < 0 ↔ y < 0 := by
  rw [erfInv_lt_iff hy, erf_zero]

/-- For `|y| < 1`, `erfInv y` is positive exactly when `y` is. -/
theorem erfInv_pos_iff {y : ℝ} (hy : |y| < 1) : 0 < erfInv y ↔ 0 < y := by
  rw [lt_erfInv_iff hy, erf_zero]

/-- For `|y| < 1`, `erfInv y` vanishes at zero only. -/
theorem erfInv_eq_zero_iff {y : ℝ} (hy : |y| < 1) : erfInv y = 0 ↔ y = 0 := by
  constructor
  · intro h
    have hvalue := erf_erfInv hy
    rwa [h, erf_zero, eq_comm] at hvalue
  · rintro rfl
    exact erfInv_zero

/-- `√π ≤ 2`. -/
private theorem sqrt_pi_le_two : √π ≤ 2 := by
  rw [show (2 : ℝ) = √(2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_le_sqrt (by linarith [Real.pi_le_four])

/-- `7 / 8 * y ≤ erfInv y` for `0 ≤ y < 1`: the error function has a slope of at most `2 / √π`. -/
theorem mul_le_erfInv {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) : 7 / 8 * y ≤ erfInv y := by
  have hy : |y| < 1 := abs_lt.mpr ⟨by linarith, h1⟩
  rw [le_erfInv_iff hy]
  have h := abs_erf_sub_erf_le (7 / 8 * y) 0
  rw [erf_zero, sub_zero, sub_zero, abs_of_nonneg (erf_nonneg (by positivity)),
    abs_of_nonneg (by positivity)] at h
  have hsqrt : (7 / 4 : ℝ) ≤ √π := by
    rw [show (7 / 4 : ℝ) = √((7 / 4) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_d2])
  have hpositive : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  refine h.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hpositive]
  nlinarith [mul_nonneg (sub_nonneg.mpr hsqrt) h0]

/-- The error function is at least half its argument on `[0, 1 / 2]`. -/
theorem half_le_erf {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : x / 2 ≤ erf x := by
  have h := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (0 : ℝ) (1 / 2))
    continuous_erf.continuousOn
    (fun t _ => (hasDerivAt_erf t).differentiableAt.differentiableWithinAt) (C := 1 / 2)
    (fun t ht => by
      rw [interior_Icc] at ht
      rw [(hasDerivAt_erf t).deriv]
      have hsq : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
      have hexp : 3 / 4 ≤ exp (-t ^ 2) := by linarith [Real.add_one_le_exp (-t ^ 2)]
      have hpositive : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
      rw [div_mul_eq_mul_div, le_div_iff₀ hpositive]
      linarith [sqrt_pi_le_two])
    0 ⟨le_rfl, by norm_num⟩ x ⟨h0, h1⟩ h0
  rw [erf_zero, sub_zero, sub_zero] at h
  linarith

/-- `erfInv y ≤ 2 y` for `0 ≤ y ≤ 1 / 4`. -/
theorem erfInv_le_two_mul {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 4) : erfInv y ≤ 2 * y := by
  have hy : |y| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [erfInv_le_iff hy]
  have h := half_le_erf (x := 2 * y) (by linarith) (by linarith)
  linarith

/-- For `|y| < 1`, `erfInv y < b` when `1 ≤ b` and `exp (-b²) < 1 - y`. -/
theorem erfInv_lt_of_exp_neg_sq_lt {y b : ℝ} (hy : |y| < 1) (hb : 1 ≤ b)
    (h : exp (-b ^ 2) < 1 - y) : erfInv y < b := by
  rw [erfInv_lt_iff hy]
  have hbound := erfc_le_exp_neg_sq hb
  unfold erfc at hbound
  linarith

/-- For `|y| < 1`, `erfInv y` is below a natural `b ≥ 1` with `1 / 2 ^ b² < 1 - y`. -/
theorem erfInv_lt_natCast {y : ℝ} (hy : |y| < 1) {b : ℕ} (hb : 1 ≤ b)
    (h : (1 : ℝ) / 2 ^ (b ^ 2) < 1 - y) : erfInv y < b := by
  refine erfInv_lt_of_exp_neg_sq_lt hy (by exact_mod_cast hb) (lt_of_le_of_lt ?_ h)
  have hpower := exp_neg_natCast_le_one_div_two_pow (b ^ 2)
  rwa [Nat.cast_pow] at hpower

/-- `erf |x| = |erf x|`. -/
theorem erf_abs (x : ℝ) : erf |x| = |erf x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (erf_nonneg hx)]
  · have h := erf_nonneg (neg_nonneg.mpr hx)
    rw [erf_neg] at h
    rw [abs_of_nonpos hx, erf_neg, abs_of_nonpos (by linarith)]

/-- On `[-m, m]` the derivative of the error function is at least `erfc m / 3`. -/
theorem erfc_div_three_le {m t : ℝ} (ht : |t| ≤ m) : erfc m / 3 ≤ 2 / √π * exp (-t ^ 2) := by
  have hm : 0 ≤ m := (abs_nonneg t).trans ht
  have hsq : t ^ 2 ≤ m ^ 2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hexp : exp (-m ^ 2) ≤ exp (-t ^ 2) := Real.exp_le_exp.mpr (by linarith)
  have hpositive : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hfactor : 1 ≤ 2 / √π := by
    rw [le_div_iff₀ hpositive]
    linarith [sqrt_pi_le_two]
  have hscaled : exp (-t ^ 2) ≤ 2 / √π * exp (-t ^ 2) :=
    le_mul_of_one_le_left (Real.exp_pos _).le hfactor
  refine le_trans ?_ hscaled
  rcases le_total 1 m with h1 | h1
  · linarith [erfc_pos m, erfc_le_exp_neg_sq h1]
  · have herfc : erfc m ≤ 1 := by
      unfold erfc
      linarith [erf_nonneg hm]
    have hthird : (1 : ℝ) / 3 ≤ exp (-m ^ 2) := by
      have h3 : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hsquare : -1 ≤ -m ^ 2 := by nlinarith
      calc (1 : ℝ) / 3 ≤ (exp 1)⁻¹ := by
            rw [one_div]
            exact inv_anti₀ (Real.exp_pos 1) h3
        _ = exp (-1) := (Real.exp_neg 1).symm
        _ ≤ exp (-m ^ 2) := Real.exp_le_exp.mpr hsquare
    linarith

/--
**The inverse error function changes slowly away from `±1`.** Between two arguments `u` and `v`
of `(-1, 1)` it changes by at most `3 / (1 - max |u| |v|)` times their distance: between the
two values the error function has a slope of at least a third of `1 - max |u| |v|`.
-/
theorem abs_erfInv_sub_erfInv_le {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) :
    |erfInv u - erfInv v| ≤ 3 / (1 - max |u| |v|) * |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · have h := this hv hu (le_of_not_ge huv)
    rwa [abs_sub_comm, max_comm, abs_sub_comm v u] at h
  have horder : erfInv u ≤ erfInv v :=
    (erfInv_le_iff hu).mpr (by rw [erf_erfInv hv]; exact huv)
  have hslope := Convex.mul_sub_le_image_sub_of_le_deriv
    (convex_Icc (-max |erfInv u| |erfInv v|) (max |erfInv u| |erfInv v|))
    continuous_erf.continuousOn
    (fun t _ => (hasDerivAt_erf t).differentiableAt.differentiableWithinAt)
    (C := erfc (max |erfInv u| |erfInv v|) / 3)
    (fun t ht => by
      rw [(hasDerivAt_erf t).deriv]
      exact erfc_div_three_le (abs_le.mpr ⟨(interior_subset ht).1, (interior_subset ht).2⟩))
    (erfInv u) (abs_le.mp (le_max_left _ _)) (erfInv v) (abs_le.mp (le_max_right _ _)) horder
  have herf : erf (max |erfInv u| |erfInv v|) = max |u| |v| := by
    rw [strictMono_erf.monotone.map_max, erf_abs, erf_abs, erf_erfInv hu, erf_erfInv hv]
  have hgap : 0 < 1 - max |u| |v| := sub_pos.mpr (max_lt hu hv)
  rw [erf_erfInv hu, erf_erfInv hv, erfc, herf] at hslope
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr horder), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr huv), div_mul_eq_mul_div, le_div_iff₀ hgap]
  linarith

end FloatLib.Numerics
