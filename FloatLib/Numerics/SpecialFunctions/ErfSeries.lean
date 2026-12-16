/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.SpecialFunctions.Erf
public import FloatLib.Numerics.SpecialFunctions.Hypergeometric
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The error function as a hypergeometric series

`erf y = 2 / √π * y * ₁F₁ (1 / 2; 3 / 2; -y²)`
([DLMF 7.11.4](https://dlmf.nist.gov/7.11.E4)). The series of the confluent function
at a rational argument `w` has the terms `w ^ k / (k ! (2 k + 1))`, so its term ratios are
rational, and the error function at a real `y` with a rational square is known by the series
family: at `y = x / √2` for a rational `x`, which is where the normal distribution function needs
it.

* `prod_hypergeometricRatio_half`: the terms of `₁F₁ (1 / 2; 3 / 2; w)`.
* `erf_eq_hypergeometric`: the identity, for a real `y` whose square is the rational `z`.
-/

@[expose] public section

open Real Filter
open scoped Topology

noncomputable section

namespace FloatLib.Numerics

/-- The terms of `₁F₁ (1 / 2; 3 / 2; w)`: the product of its first `k` term ratios is
`w ^ k / (k ! (2 k + 1))`. -/
theorem prod_hypergeometricRatio_half (w : ℚ) (k : ℕ) :
    ∏ j ∈ Finset.range k, hypergeometricRatio [1 / 2] [3 / 2] w j =
      w ^ k / ((k.factorial : ℚ) * (2 * (k : ℚ) + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have : (0 : ℚ) < (k.factorial : ℚ) := by positivity
      have : (0 : ℚ) < 2 * (k : ℚ) + 1 := by positivity
      rw [Finset.prod_range_succ, ih, hypergeometricRatio_def, Nat.factorial_succ]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      push_cast
      field_simp
      ring

/-- The lower parameter `3 / 2` is not zero or a negative integer. -/
private theorem lower_ne : ∀ q ∈ [(3 / 2 : ℚ)], ∀ m : ℕ, q ≠ -(m : ℚ) := by
  intro q hq m h
  rw [List.mem_singleton] at hq
  subst hq
  linarith [Nat.cast_nonneg (α := ℚ) m]

/-- The series `∑ w ^ k / (k ! (2 k + 1))` sums to `₁F₁ (1 / 2; 3 / 2; w)` at a rational `w`. -/
theorem hasSum_hypergeometric_half (w : ℚ) :
    HasSum (fun k : ℕ => ((w ^ k / ((k.factorial : ℚ) * (2 * (k : ℚ) + 1)) : ℚ) : ℝ))
      (hypergeometric [1 / 2] [3 / 2] w) := by
  have h := hasSum_hypergeometric (a := [1 / 2]) (b := [3 / 2]) (by simp) lower_ne w
  simpa only [prod_hypergeometricRatio_half] using h

/--
**The error function by its hypergeometric series.** For a real `y` whose square is the rational
`z`, `erf y = 2 / √π * (y * ₁F₁ (1 / 2; 3 / 2; -z))`.
-/
theorem erf_eq_hypergeometric {y : ℝ} {z : ℚ} (hz : y ^ 2 = (z : ℝ)) :
    erf y = 2 / √π * (y * hypergeometric [1 / 2] [3 / 2] ((-z : ℚ) : ℝ)) := by
  have hnonneg : ∀ {t : ℝ}, 0 ≤ t → t ^ 2 = (z : ℝ) →
      ∫ s in (0 : ℝ)..t, exp (-s ^ 2) = t * hypergeometric [1 / 2] [3 / 2] ((-z : ℚ) : ℝ) := by
    intro t ht htz
    have hsum := (hasSum_hypergeometric_half (-z)).tendsto_sum_nat
    have hscaled := hsum.const_mul t
    have hterms : ∀ n : ℕ, t * ∑ k ∈ Finset.range n,
        (((-z) ^ k / ((k.factorial : ℚ) * (2 * (k : ℚ) + 1)) : ℚ) : ℝ) =
          ∑ k ∈ Finset.range n, (-1) ^ k * t ^ (2 * k + 1) / ((k.factorial : ℝ) * (2 * k + 1)) := by
      intro n
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hpower : t ^ (2 * k + 1) = t * (t ^ 2) ^ k := by
        rw [pow_succ, pow_mul, mul_comm]
      push_cast
      rw [← htz, neg_pow, hpower]
      ring
    have hbound : Tendsto (fun n : ℕ => t ^ (2 * n + 1) / ((n.factorial : ℝ) * (2 * n + 1)))
        atTop (𝓝 0) := by
      have hbase := (FloorSemiring.tendsto_pow_div_factorial_atTop (t ^ 2)).const_mul t
      rw [mul_zero] at hbase
      refine squeeze_zero (fun n => by positivity) (fun n => ?_) hbase
      have hodd : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hfactorial : (0 : ℝ) < (n.factorial : ℝ) := by positivity
      have hpower : t ^ (2 * n + 1) = t * (t ^ 2) ^ n := by
        rw [pow_succ, pow_mul, mul_comm]
      rw [hpower, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ht
      exact div_le_div_of_nonneg_left (by positivity) hfactorial
        (le_mul_of_one_le_right hfactorial.le hodd)
    have hlimit : Tendsto (fun n : ℕ => t * ∑ k ∈ Finset.range n,
        (((-z) ^ k / ((k.factorial : ℚ) * (2 * (k : ℚ) + 1)) : ℚ) : ℝ)) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, exp (-s ^ 2))) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hbound
      rw [Real.dist_eq, hterms n, abs_sub_comm]
      exact abs_integral_exp_neg_sq_sub_sum_le n ht
    exact tendsto_nhds_unique hlimit hscaled
  rcases le_total 0 y with hy | hy
  · rw [erf, hnonneg hy hz]
  · have hneg := hnonneg (t := -y) (by linarith) (by rw [neg_sq]; exact hz)
    have hodd := erf_neg y
    rw [erf, hneg] at hodd
    rw [← neg_neg (erf y), ← hodd]
    ring

end FloatLib.Numerics
