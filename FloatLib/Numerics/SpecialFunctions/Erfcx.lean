/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.SpecialFunctions.Erf

/-!
# The scaled complementary error function

`Numerics.erfcx x = exp (x²) erfc x` is the complementary error function without its Gaussian
decay: as `x` grows, `erfc x` falls below the least positive number of every format, and
`erfcx x` stays about `1 / (√π x)`.

## Main statements

* `hasDerivAt_erfcx`: the derivative is `2 x erfcx x - 2 / √π`.
* `erfcx_asymptotic`: for `0 < x` and every `K`, the sum of the first `K` terms
  `erfcxTerm x k = ∏ j < k, -(j + 1 / 2) / x²` of the asymptotic expansion of `√π x erfcx x`
  ([DLMF 7.12.1](https://dlmf.nist.gov/7.12.E1)) errs with the sign of the next term: `(-1) ^ K (√π x erfcx x - ∑ k < K, …) ≥ 0`.
* `sum_erfcxTerm_le`, `le_sum_erfcxTerm`: so `√π x erfcx x` lies between the sum of an even
  number of terms and the sum with one more. This encloses the function at a large argument
  with rational arithmetic alone.
* `mul_erfcx_le`: `x erfcx x ≤ 1 / √π` for `0 ≤ x`, the expansion with one term.
* `erfcx_le_one`: `erfcx x ≤ 1` for `0 ≤ x`, and `erfcx_lt_two_mul_exp`: `erfcx x < 2 exp (x²)`.
* `erfcx_neg`: `erfcx (-x) = 2 exp (x²) - erfcx x`.
* `abs_erfcx_sub_erfcx_le`: between two arguments the function changes by at most
  `erfcxSlope m = 4 m exp (m²) + 2 / √π` times their distance, where `m` is how far the smaller
  one is below zero. Between nonnegative arguments that is `2 / √π`.

## References

* NIST Digital Library of Mathematical Functions, §7.12(i): https://dlmf.nist.gov/7.12
-/

@[expose] public section

open Real Filter Set
open scoped Topology

noncomputable section

namespace FloatLib.Numerics

/-- The scaled complementary error function `exp (x²) erfc x`. -/
def erfcx (x : ℝ) : ℝ :=
  exp (x ^ 2) * erfc x

/-- `erfcx 0 = 1`. -/
@[simp] theorem erfcx_zero : erfcx 0 = 1 := by
  simp [erfcx, erfc]

/-- The scaled complementary error function is positive. -/
theorem erfcx_pos (x : ℝ) : 0 < erfcx x :=
  mul_pos (exp_pos _) (erfc_pos x)

/-- `erfcx (-x) = 2 exp (x²) - erfcx x`. -/
theorem erfcx_neg (x : ℝ) : erfcx (-x) = 2 * exp (x ^ 2) - erfcx x := by
  rw [erfcx, erfcx, erfc, erfc, erf_neg, neg_sq]
  ring

/-- `erfcx x < 2 exp (x²)`. -/
theorem erfcx_lt_two_mul_exp (x : ℝ) : erfcx x < 2 * exp (x ^ 2) := by
  rw [erfcx, mul_comm]
  exact mul_lt_mul_of_pos_right (erfc_lt_two x) (exp_pos _)

/-- `exp (x²) exp (-x²) = 1`. -/
private theorem exp_sq_mul_exp_neg_sq (x : ℝ) : exp (x ^ 2) * exp (-x ^ 2) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- The derivative of the Gaussian `exp (-y²)`. -/
private theorem hasDerivAt_exp_neg_sq (y : ℝ) :
    HasDerivAt (fun y : ℝ => exp (-y ^ 2)) (exp (-y ^ 2) * (-(2 * y))) y := by
  have h := ((hasDerivAt_pow 2 y).neg).exp
  simpa using h

/-- The derivative of the scaled complementary error function is `2 x erfcx x - 2 / √π`. -/
theorem hasDerivAt_erfcx (x : ℝ) : HasDerivAt erfcx (2 * x * erfcx x - 2 / √π) x := by
  have hexp : HasDerivAt (fun y : ℝ => exp (y ^ 2)) (exp (x ^ 2) * (2 * x)) x := by
    have h := (hasDerivAt_pow 2 x).exp
    simpa using h
  have herfc : HasDerivAt erfc (-(2 / √π * exp (-x ^ 2))) x := (hasDerivAt_erf x).const_sub 1
  have h : HasDerivAt erfcx
      (exp (x ^ 2) * (2 * x) * erfc x + exp (x ^ 2) * -(2 / √π * exp (-x ^ 2))) x :=
    hexp.mul herfc
  have hvalue : 2 * x * erfcx x - 2 / √π =
      exp (x ^ 2) * (2 * x) * erfc x + exp (x ^ 2) * -(2 / √π * exp (-x ^ 2)) := by
    unfold erfcx
    linear_combination (2 / √π) * exp_sq_mul_exp_neg_sq x
  rw [hvalue]
  exact h

/-! ## The asymptotic expansion -/

/-- The term `k` of the asymptotic expansion of `√π x erfcx x`: `∏ j < k, -(j + 1 / 2) / x²`,
which is `(-1) ^ k (2 k - 1)!! / (2 x²) ^ k`. -/
def erfcxTerm (x : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (-((j : ℝ) + 1 / 2) / x ^ 2)

/-- The coefficient `∏ j < k, -(j + 1 / 2)` of the term `k`. -/
private def coefficient (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (-((j : ℝ) + 1 / 2))

/-- The next coefficient. -/
private theorem coefficient_succ (k : ℕ) :
    coefficient (k + 1) = coefficient k * (-((k : ℝ) + 1 / 2)) :=
  Finset.prod_range_succ _ _

/-- The coefficients alternate in sign. -/
private theorem neg_one_pow_mul_coefficient_nonneg (k : ℕ) : 0 ≤ (-1) ^ k * coefficient k := by
  induction k with
  | zero => simp [coefficient]
  | succ k ih =>
    have hform : (-1 : ℝ) ^ (k + 1) * coefficient (k + 1) =
        (-1) ^ k * coefficient k * ((k : ℝ) + 1 / 2) := by
      rw [coefficient_succ, pow_succ]
      ring
    rw [hform]
    exact mul_nonneg ih (by positivity)

/-- The term `k` is its coefficient over `x ^ (2 k)`. -/
private theorem erfcxTerm_eq {x : ℝ} (hx : x ≠ 0) (k : ℕ) :
    erfcxTerm x k = x * (coefficient k * x⁻¹ ^ (2 * k + 1)) := by
  rw [erfcxTerm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, coefficient,
    pow_succ x⁻¹ (2 * k), ← pow_mul, div_eq_mul_inv, ← inv_pow]
  have hinv : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  linear_combination
    (-(∏ j ∈ Finset.range k, (-((j : ℝ) + 1 / 2))) * x⁻¹ ^ (2 * k)) * hinv

/-- The derivative of the Gaussian times the first `K` terms of the expansion of `√π erfc y`. -/
private theorem hasDerivAt_partial (K : ℕ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt
      (fun y : ℝ => exp (-y ^ 2) * ∑ k ∈ Finset.range K, coefficient k * y⁻¹ ^ (2 * k + 1))
      (exp (-y ^ 2) * (2 * coefficient K * y⁻¹ ^ (2 * K) - 2)) y := by
  induction K with
  | zero =>
    have hvalue : exp (-y ^ 2) * (2 * coefficient 0 * y⁻¹ ^ (2 * 0) - 2) = 0 := by
      simp [coefficient]
    rw [hvalue]
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    exact hasDerivAt_const y (0 : ℝ)
  | succ K ih =>
    have hpow : HasDerivAt (fun y : ℝ => y⁻¹ ^ (2 * K + 1))
        (((2 * K + 1 : ℕ) : ℝ) * y⁻¹ ^ (2 * K) * (-(y ^ 2)⁻¹)) y := by
      have h := (hasDerivAt_inv hy).fun_pow (2 * K + 1)
      rwa [Nat.add_sub_cancel] at h
    have hsum : HasDerivAt
        (fun y : ℝ => exp (-y ^ 2) * ∑ k ∈ Finset.range K, coefficient k * y⁻¹ ^ (2 * k + 1) +
          exp (-y ^ 2) * (coefficient K * y⁻¹ ^ (2 * K + 1)))
        (exp (-y ^ 2) * (2 * coefficient K * y⁻¹ ^ (2 * K) - 2) +
          (exp (-y ^ 2) * (-(2 * y)) * (coefficient K * y⁻¹ ^ (2 * K + 1)) +
            exp (-y ^ 2) * (coefficient K *
              (((2 * K + 1 : ℕ) : ℝ) * y⁻¹ ^ (2 * K) * (-(y ^ 2)⁻¹))))) y :=
      ih.add ((hasDerivAt_exp_neg_sq y).mul (hpow.const_mul (coefficient K)))
    have hfun : (fun y : ℝ =>
        exp (-y ^ 2) * ∑ k ∈ Finset.range (K + 1), coefficient k * y⁻¹ ^ (2 * k + 1)) =
        fun y : ℝ => exp (-y ^ 2) * ∑ k ∈ Finset.range K, coefficient k * y⁻¹ ^ (2 * k + 1) +
          exp (-y ^ 2) * (coefficient K * y⁻¹ ^ (2 * K + 1)) := by
      funext t
      rw [Finset.sum_range_succ, mul_add]
    rw [hfun]
    convert hsum using 1
    have hinv : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
    rw [coefficient_succ, ← inv_pow]
    push_cast
    linear_combination (2 * exp (-y ^ 2) * coefficient K * y⁻¹ ^ (2 * K)) * hinv

/-- For `0 < x`, the first `K` terms of the expansion of `√π erfc x` err with the sign of the
next term. -/
private theorem remainder_nonneg (K : ℕ) {x : ℝ} (hx : 0 < x) :
    0 ≤ (-1) ^ K * (√π * erfc x -
      exp (-x ^ 2) * ∑ k ∈ Finset.range K, coefficient k * x⁻¹ ^ (2 * k + 1)) := by
  have hpi : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hderiv : ∀ y : ℝ, 0 < y → HasDerivAt
      (fun y : ℝ => (-1) ^ K * (√π * erfc y -
        exp (-y ^ 2) * ∑ k ∈ Finset.range K, coefficient k * y⁻¹ ^ (2 * k + 1)))
      (-(2 * exp (-y ^ 2) * ((-1) ^ K * coefficient K) * y⁻¹ ^ (2 * K))) y := by
    intro y hy
    have herfc : HasDerivAt erfc (-(2 / √π * exp (-y ^ 2))) y := (hasDerivAt_erf y).const_sub 1
    have h : HasDerivAt
        (fun y : ℝ => (-1) ^ K * (√π * erfc y -
          exp (-y ^ 2) * ∑ k ∈ Finset.range K, coefficient k * y⁻¹ ^ (2 * k + 1)))
        ((-1) ^ K * (√π * -(2 / √π * exp (-y ^ 2)) -
          exp (-y ^ 2) * (2 * coefficient K * y⁻¹ ^ (2 * K) - 2))) y :=
      ((herfc.const_mul √π).sub (hasDerivAt_partial K hy.ne')).const_mul ((-1 : ℝ) ^ K)
    convert h using 1
    field_simp
    ring
  have hantitone : AntitoneOn
      (fun y : ℝ => (-1) ^ K * (√π * erfc y -
        exp (-y ^ 2) * ∑ k ∈ Finset.range K, coefficient k * y⁻¹ ^ (2 * k + 1))) (Ici x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici x)
      (fun y hy => (hderiv y (hx.trans_le hy)).continuousAt.continuousWithinAt)
      (fun y hy => (hderiv y
        (hx.trans_le (interior_subset hy))).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have hy0 : 0 < y := hx.trans_le (interior_subset hy)
    rw [(hderiv y hy0).deriv]
    have hterm : 0 ≤ 2 * exp (-y ^ 2) * ((-1) ^ K * coefficient K) * y⁻¹ ^ (2 * K) :=
      mul_nonneg (mul_nonneg (by positivity) (neg_one_pow_mul_coefficient_nonneg K))
        (pow_nonneg (inv_nonneg.mpr hy0.le) _)
    linarith
  have hlimit : Tendsto
      (fun y : ℝ => (-1) ^ K * (√π * erfc y -
        exp (-y ^ 2) * ∑ k ∈ Finset.range K, coefficient k * y⁻¹ ^ (2 * k + 1))) atTop
      (𝓝 ((-1) ^ K * (√π * (1 - 1) -
        0 * ∑ k ∈ Finset.range K, coefficient k * (0 : ℝ) ^ (2 * k + 1)))) := by
    refine Tendsto.const_mul _ (Tendsto.sub
      ((tendsto_const_nhds.sub tendsto_erf_atTop).const_mul _) (Tendsto.mul ?_ ?_))
    · exact Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num)))
    · exact tendsto_finsetSum _ fun k _ =>
        (tendsto_inv_atTop_zero.pow (2 * k + 1)).const_mul _
  have hge := le_of_tendsto hlimit ((eventually_ge_atTop x).mono fun y hy =>
    hantitone (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy)
  rw [sub_self, mul_zero, zero_mul, sub_zero, mul_zero] at hge
  exact hge

/--
**The asymptotic expansion errs with the sign of the next term.** For `0 < x` and every `K`,
`(-1) ^ K (√π x erfcx x - ∑ k < K, erfcxTerm x k)` is not negative (DLMF 7.12.1).
-/
theorem erfcx_asymptotic {x : ℝ} (hx : 0 < x) (K : ℕ) :
    0 ≤ (-1) ^ K * (√π * x * erfcx x - ∑ k ∈ Finset.range K, erfcxTerm x k) := by
  have hsum : ∑ k ∈ Finset.range K, erfcxTerm x k =
      x * ∑ k ∈ Finset.range K, coefficient k * x⁻¹ ^ (2 * k + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => erfcxTerm_eq hx.ne' k
  have hform : (-1) ^ K * (√π * x * erfcx x - ∑ k ∈ Finset.range K, erfcxTerm x k) =
      x * exp (x ^ 2) * ((-1) ^ K * (√π * erfc x -
        exp (-x ^ 2) * ∑ k ∈ Finset.range K, coefficient k * x⁻¹ ^ (2 * k + 1))) := by
    rw [hsum, erfcx]
    linear_combination ((-1) ^ K * x * ∑ k ∈ Finset.range K,
      coefficient k * x⁻¹ ^ (2 * k + 1)) * exp_sq_mul_exp_neg_sq x
  rw [hform]
  exact mul_nonneg (mul_nonneg hx.le (exp_pos _).le) (remainder_nonneg K hx)

/-- For `0 < x`, an even number of terms of the expansion is at most `√π x erfcx x`. -/
theorem sum_erfcxTerm_le {x : ℝ} (hx : 0 < x) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), erfcxTerm x k ≤ √π * x * erfcx x := by
  have h := erfcx_asymptotic hx (2 * m)
  rw [pow_mul, neg_one_sq, one_pow, one_mul] at h
  linarith

/-- For `0 < x`, `√π x erfcx x` is at most an odd number of terms of the expansion. -/
theorem le_sum_erfcxTerm {x : ℝ} (hx : 0 < x) (m : ℕ) :
    √π * x * erfcx x ≤ ∑ k ∈ Finset.range (2 * m + 1), erfcxTerm x k := by
  have h := erfcx_asymptotic hx (2 * m + 1)
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at h
  linarith

/-- `x erfcx x ≤ 1 / √π` for `0 ≤ x`. -/
theorem mul_erfcx_le {x : ℝ} (hx : 0 ≤ x) : x * erfcx x ≤ 1 / √π := by
  have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  rcases hx.eq_or_lt with rfl | hpos
  · rw [zero_mul]
    positivity
  · have h := le_sum_erfcxTerm hpos 0
    rw [mul_zero, zero_add, Finset.sum_range_one, erfcxTerm, Finset.range_zero,
      Finset.prod_empty] at h
    rw [le_div_iff₀ hpi]
    linarith

/-! ## Bounds and the slope -/

/-- `erfcx x ≤ 1` for `0 ≤ x`: the function decreases on the nonnegative reals. -/
theorem erfcx_le_one {x : ℝ} (hx : 0 ≤ x) : erfcx x ≤ 1 := by
  have hantitone : AntitoneOn erfcx (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun y _ => (hasDerivAt_erfcx y).continuousAt.continuousWithinAt)
      (fun y _ => (hasDerivAt_erfcx y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [(hasDerivAt_erfcx y).deriv]
    have hmills := mul_erfcx_le (x := y) (interior_subset hy)
    have hsplit : 2 / √π = 2 * (1 / √π) := by ring
    rw [hsplit]
    linarith
  have h := hantitone (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  rwa [erfcx_zero] at h

/-- The slope bound `4 m exp (m²) + 2 / √π` of `erfcx` on `[-m, ∞)`. -/
def erfcxSlope (m : ℝ) : ℝ :=
  4 * m * exp (m ^ 2) + 2 / √π

/-- On the nonnegative reals the slope bound is `2 / √π`. -/
@[simp] theorem erfcxSlope_zero : erfcxSlope 0 = 2 / √π := by
  simp [erfcxSlope]

/-- The slope bound is not negative for `0 ≤ m`. -/
theorem erfcxSlope_nonneg {m : ℝ} (hm : 0 ≤ m) : 0 ≤ erfcxSlope m := by
  unfold erfcxSlope
  positivity

/-- For `0 ≤ m`, between two arguments of `[-m, ∞)` the function changes by at most
`erfcxSlope m` times their distance. -/
private theorem abs_erfcx_sub_erfcx_le_of_le {m x y : ℝ} (hm : 0 ≤ m) (hx : -m ≤ x)
    (hy : -m ≤ y) : |erfcx x - erfcx y| ≤ erfcxSlope m * |x - y| := by
  unfold erfcxSlope
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := erfcx)
    (C := 4 * m * exp (m ^ 2) + 2 / √π) (s := Ici (-m))
    (fun t _ => (hasDerivAt_erfcx t).differentiableAt)
    (fun t ht => by
      have hconstant : 0 ≤ 2 / √π := by positivity
      have hgrowth : 0 ≤ 4 * m * exp (m ^ 2) := by positivity
      have hsplit : 2 / √π = 2 * (1 / √π) := by ring
      rw [(hasDerivAt_erfcx t).deriv, Real.norm_eq_abs, abs_le]
      rcases le_total 0 t with ht0 | ht0
      · have hmills := mul_erfcx_le ht0
        have hnonneg : 0 ≤ t * erfcx t := mul_nonneg ht0 (erfcx_pos t).le
        constructor <;> linarith
      · have hlower : -m ≤ t := ht
        have hsq : t ^ 2 ≤ m ^ 2 := by nlinarith
        have hbound : erfcx t ≤ 2 * exp (m ^ 2) :=
          (erfcx_lt_two_mul_exp t).le.trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq) (by norm_num))
        have hproduct : -t * erfcx t ≤ m * (2 * exp (m ^ 2)) :=
          mul_le_mul (by linarith) hbound (erfcx_pos t).le hm
        have hnonpos : t * erfcx t ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg ht0 (erfcx_pos t).le
        constructor <;> linarith)
    (convex_Ici _) (mem_Ici.mpr hy) (mem_Ici.mpr hx)
  simpa [Real.norm_eq_abs] using h

/--
**The scaled complementary error function changes slowly on a half-line.** Between two arguments
it changes by at most `erfcxSlope m = 4 m exp (m²) + 2 / √π` times their distance, where `m` is
how far the smaller one is below zero, `max 0 (-min x y)`. Between nonnegative arguments the
slope is `2 / √π`.
-/
theorem abs_erfcx_sub_erfcx_le (x y : ℝ) :
    |erfcx x - erfcx y| ≤ erfcxSlope (max 0 (-min x y)) * |x - y| := by
  have hx : -max 0 (-min x y) ≤ x := by
    have h := le_max_right 0 (-min x y)
    linarith [min_le_left x y]
  have hy : -max 0 (-min x y) ≤ y := by
    have h := le_max_right 0 (-min x y)
    linarith [min_le_right x y]
  exact abs_erfcx_sub_erfcx_le_of_le (le_max_left _ _) hx hy

end FloatLib.Numerics
