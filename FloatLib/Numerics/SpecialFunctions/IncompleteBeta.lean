/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.SpecialFunctions.Gamma
public import FloatLib.Numerics.SpecialFunctions.PowerSlope
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Probability.Distributions.Beta
public import Aesop

/-!
# The regularized incomplete beta function

`Numerics.betainc a b x` is the regularized incomplete beta function
`I_x (a, b) = (∫₀ˣ t ^ (a - 1) (1 - t) ^ (b - 1) dt) / B (a, b)`
([DLMF 8.17.2](https://dlmf.nist.gov/8.17.E2)), with Mathlib's
beta function `ProbabilityTheory.beta a b = Γ a Γ b / Γ (a + b)`. The name is that of the array
libraries. The statements are for `0 < a`, `0 < b` and `0 ≤ x ≤ 1`.

## Main statements

* `integral_beta`: `∫₀¹ t ^ (a - 1) (1 - t) ^ (b - 1) dt = B (a, b)` at real parameters, so
  `betainc a b 1 = 1` (`betainc_one`).
* `betainc_add_betainc`: `I_x (a, b) + I_{1 - x} (b, a) = 1`, so `I_{1/2} (a, a) = 1 / 2`
  (`betainc_half_self`).
* `betainc_nonneg`, `betainc_le_one`, `betainc_pos`: the function is in `[0, 1]`, and positive
  for `0 < x`.
* `hasSum_betaincTerm`: for `0 < x < 1`, the series with the terms
  `betaincTerm a b x k = ∏ j < k, x (a + b + j) / (a + 1 + j)` sums to
  `a ∫₀ˣ t ^ (a - 1) (1 - t) ^ (b - 1) dt / (x ^ a (1 - x) ^ b)`
  ([DLMF 8.17.8](https://dlmf.nist.gov/8.17.E8)). Its terms are
  positive. It comes from a finite identity: the first `K` terms times `x ^ a (1 - x) ^ b` are
  the integral of `t ^ (a - 1) (1 - t) ^ (b - 1) (a - (a + K) c_K t ^ K)`.
* `betainc_eq_exp_mul`: so `I_x (a, b) = exp (a log x + b log (1 - x) + lgamma (a + b) -
  lgamma (a + 1) - lgamma b)` times the sum of that series, the form that is evaluated.
* `betainc_natCast`: at whole numbers `m ≥ 1` and `n ≥ 1`,
  `I_x (m, n) = x ^ m ∑_{k < n} C(m - 1 + k, k) (1 - x) ^ k` for every real `x`, a polynomial
  with natural coefficients. The polynomial has the derivative `t ^ (m - 1) (1 - t) ^ (n - 1)`
  times `n C(m + n - 1, n)`, it is `0` at `0` and `1` at `1`, so it is the integral over `[0, x]`
  divided by the integral over `[0, 1]`.
* `abs_betainc_sub_betainc_le`: between `(a, b, x)` and `(a', b', x')` with positive parameters
  and `x`, `x'` in `(0, 1)` the function changes by at most `betaincShapeSlope a a' b |a - a'| +
  betaincShapeSlope b b' a' |b - b'|` plus a bound of the density between `x` and `x'` times
  `|x - x'|`, which is how the errors of its arguments are propagated. The slopes in the
  parameters are uniform in `x` (`abs_betainc_sub_betainc_left_le`,
  `abs_betainc_sub_betainc_middle_le`), and `hasDerivAt_betainc_right` is the density.
-/

@[expose] public section

open Real MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace FloatLib.Numerics

/-- The regularized incomplete beta function
`I_x (a, b) = (∫₀ˣ t ^ (a - 1) (1 - t) ^ (b - 1) dt) / B (a, b)`, with Mathlib's
`ProbabilityTheory.beta`. -/
def betainc (a b x : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)) / ProbabilityTheory.beta a b

/-- `I_0 (a, b) = 0`. -/
@[simp] theorem betainc_zero (a b : ℝ) : betainc a b 0 = 0 := by
  rw [betainc, intervalIntegral.integral_same, zero_div]

/-! ## The integrand -/

/-- For `0 < a` and `0 ≤ x < 1`, `t ^ (a - 1)` times a function that is continuous on `[0, x]`
is interval integrable there. -/
private theorem intervalIntegrable_rpow_mul {a : ℝ} (ha : 0 < a) {x : ℝ} (hx0 : 0 ≤ x)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 x)) :
    IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * g t) volume 0 x := by
  refine (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn ?_
  rwa [uIcc_of_le hx0]

/-- `(1 - t) ^ p` is continuous on `[0, x]` for `x < 1`. -/
private theorem continuousOn_one_sub_rpow (p : ℝ) {x : ℝ} (hx1 : x < 1) :
    ContinuousOn (fun t : ℝ => (1 - t) ^ p) (Icc 0 x) :=
  ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl (by linarith [ht.2])

/-- The integrand of the beta function is interval integrable on `[0, x]` for `0 < a` and
`0 ≤ x < 1`. -/
private theorem intervalIntegrable_integrand {a : ℝ} (ha : 0 < a) (b : ℝ) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) volume 0 x :=
  intervalIntegrable_rpow_mul ha hx0 (continuousOn_one_sub_rpow (b - 1) hx1)

/-- The integrand of the beta function is interval integrable on `[x, 1]` for `0 < b` and
`0 < x ≤ 1`. -/
private theorem intervalIntegrable_integrand_right (a : ℝ) {b : ℝ} (hb : 0 < b) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) :
    IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) volume x 1 := by
  have h := (intervalIntegrable_integrand hb a (x := 1 - x) (by linarith)
    (by linarith)).comp_sub_left 1
  simp only [sub_sub_cancel, sub_zero] at h
  refine h.symm.congr fun t _ => ?_
  ring

/-- The integrand of the beta function is interval integrable on `[0, 1]` for `0 < a` and
`0 < b`. -/
private theorem intervalIntegrable_integrand_unit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) volume 0 1 :=
  (intervalIntegrable_integrand ha b (x := 1 / 2) (by norm_num) (by norm_num)).trans
    (intervalIntegrable_integrand_right a hb (by norm_num) (by norm_num))

/-- The integrand of the beta function is positive on `(0, 1)`. -/
private theorem integrand_pos (a b : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < t ^ (a - 1) * (1 - t) ^ (b - 1) :=
  mul_pos (Real.rpow_pos_of_pos ht0 _) (Real.rpow_pos_of_pos (by linarith) _)

/-- **The beta integral at real parameters**:
`∫₀¹ t ^ (a - 1) (1 - t) ^ (b - 1) dt = B (a, b)` for `0 < a` and `0 < b`. -/
theorem integral_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) = ProbabilityTheory.beta a b := by
  have hcomplex : Complex.betaIntegral a b =
      ((∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hleft := Complex.ofReal_cpow ht.1 (a - 1)
    have hright := Complex.ofReal_cpow (x := 1 - t) (by linarith [ht.2]) (b - 1)
    push_cast at hleft hright ⊢
    rw [hleft, hright]
  rw [ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb, hcomplex, Complex.ofReal_re]

/-- `I_1 (a, b) = 1` for `0 < a` and `0 < b`. -/
theorem betainc_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : betainc a b 1 = 1 := by
  rw [betainc, integral_beta ha hb, div_self (ProbabilityTheory.beta_pos ha hb).ne']

/-- **The reflection of the incomplete beta function**: `I_x (a, b) + I_{1 - x} (b, a) = 1` for
`0 < a`, `0 < b` and `0 ≤ x ≤ 1`. -/
theorem betainc_add_betainc {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) : betainc a b x + betainc b a (1 - x) = 1 := by
  have hbeta := ProbabilityTheory.beta_pos ha hb
  have hsymm : ProbabilityTheory.beta b a = ProbabilityTheory.beta a b := by
    rw [ProbabilityTheory.beta, ProbabilityTheory.beta, mul_comm, add_comm]
  have hreflect : ∫ t in (0 : ℝ)..(1 - x), t ^ (b - 1) * (1 - t) ^ (a - 1) =
      ∫ t in x..1, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ => t ^ (b - 1) * (1 - t) ^ (a - 1)) 1 (a := x) (b := 1)
    simp only [sub_sub_cancel, sub_self] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  have hleft : IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) volume 0 x := by
    rcases hx1.eq_or_lt with rfl | hlt
    · exact intervalIntegrable_integrand_unit ha hb
    · exact intervalIntegrable_integrand ha b hx0 hlt
  have hright : IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) volume x 1 := by
    rcases hx0.eq_or_lt with rfl | hlt
    · exact intervalIntegrable_integrand_unit ha hb
    · exact intervalIntegrable_integrand_right a hb hlt hx1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hleft hright
  rw [betainc, betainc, hsymm, hreflect, ← add_div, hsplit, integral_beta ha hb, div_self hbeta.ne']

/-- `I_{1/2} (a, a) = 1 / 2` for `0 < a`, by the reflection `betainc_add_betainc`. -/
theorem betainc_half_self {a : ℝ} (ha : 0 < a) : betainc a a (1 / 2) = 1 / 2 := by
  have h := betainc_add_betainc ha ha (x := 1 / 2) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  linarith

/-- `0 ≤ I_x (a, b)` for `0 < a`, `0 < b` and `0 ≤ x ≤ 1`. -/
theorem betainc_nonneg {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ betainc a b x := by
  refine div_nonneg (intervalIntegral.integral_nonneg hx0 fun t ht => ?_)
    (ProbabilityTheory.beta_pos ha hb).le
  exact mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (by linarith [ht.2]) _)

/-- `I_x (a, b) ≤ 1` for `0 < a`, `0 < b` and `0 ≤ x ≤ 1`. -/
theorem betainc_le_one {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    betainc a b x ≤ 1 := by
  have hother := betainc_nonneg hb ha (x := 1 - x) (by linarith) (by linarith)
  linarith [betainc_add_betainc ha hb hx0 hx1]

/-- `0 < I_x (a, b)` for `0 < a`, `0 < b` and `0 < x ≤ 1`. -/
theorem betainc_pos {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 < betainc a b x := by
  have hintegrable : IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1))
      volume 0 x := by
    rcases hx1.eq_or_lt with rfl | hlt
    · exact intervalIntegrable_integrand_unit ha hb
    · exact intervalIntegrable_integrand ha b hx0.le hlt
  refine div_pos ?_ (ProbabilityTheory.beta_pos ha hb)
  exact intervalIntegral.intervalIntegral_pos_of_pos_on hintegrable
    (fun t ht => integrand_pos a b ht.1 (ht.2.trans_le hx1)) hx0

/-! ## The series -/

/-- The term `k` of the series of the incomplete beta function:
`∏ j < k, x (a + b + j) / (a + 1 + j)`, which is `(a + b)_k / (a + 1)_k x ^ k`. -/
def betaincTerm (a b x : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (x * (a + b + j) / (a + 1 + j))

/-- The coefficient `(a + b)_k / (a + 1)_k` of the term `k`. -/
private def coefficient (a b : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, ((a + b + j) / (a + 1 + j))

/-- The next coefficient. -/
private theorem coefficient_succ (a b : ℝ) (k : ℕ) :
    coefficient a b (k + 1) = coefficient a b k * ((a + b + k) / (a + 1 + k)) :=
  Finset.prod_range_succ _ _

/-- The coefficients are positive for `0 < a` and `0 < b`. -/
private theorem coefficient_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    0 < coefficient a b k :=
  Finset.prod_pos fun j _ => by positivity

/-- The term `k` is its coefficient times `x ^ k`. -/
private theorem betaincTerm_eq (a b x : ℝ) (k : ℕ) :
    betaincTerm a b x k = coefficient a b k * x ^ k := by
  rw [betaincTerm, coefficient]
  simp only [mul_div_assoc]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, mul_comm]

/-- The weight `t ^ p (1 - t) ^ b` has the derivative `t ^ p (1 - t) ^ b (p / t - b / (1 - t))`
on `(0, 1)`. -/
private theorem hasDerivAt_weight (p b : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun t : ℝ => t ^ p * (1 - t) ^ b)
      (t ^ p * (1 - t) ^ b * (p / t - b / (1 - t))) t := by
  have hone : 0 < 1 - t := by linarith
  have hleft : HasDerivAt (fun t : ℝ => t ^ p) (p * t ^ (p - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
  have hinner : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have hright : HasDerivAt (fun t : ℝ => (1 - t) ^ b) (-1 * b * (1 - t) ^ (b - 1)) t :=
    hinner.rpow_const (Or.inl hone.ne')
  have h : HasDerivAt (fun t : ℝ => t ^ p * (1 - t) ^ b)
      (p * t ^ (p - 1) * (1 - t) ^ b + t ^ p * (-1 * b * (1 - t) ^ (b - 1))) t :=
    hleft.mul hright
  have hvalue : t ^ p * (1 - t) ^ b * (p / t - b / (1 - t)) =
      p * t ^ (p - 1) * (1 - t) ^ b + t ^ p * (-1 * b * (1 - t) ^ (b - 1)) := by
    rw [Real.rpow_sub_one ht0.ne', Real.rpow_sub_one hone.ne']
    field_simp
    ring
  rw [hvalue]
  exact h

/-- The derivative of the first `K` terms of the series times the weight `t ^ a (1 - t) ^ b`. -/
private theorem hasDerivAt_partial {a : ℝ} (ha : 0 < a) (b : ℝ) (K : ℕ) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) :
    HasDerivAt
      (fun t : ℝ => ∑ k ∈ Finset.range K, coefficient a b k * (t ^ (a + k) * (1 - t) ^ b))
      (t ^ (a - 1) * ((1 - t) ^ (b - 1) * (a - (a + K) * coefficient a b K * t ^ K))) t := by
  induction K with
  | zero =>
    have hvalue : t ^ (a - 1) * ((1 - t) ^ (b - 1) *
        (a - (a + ((0 : ℕ) : ℝ)) * coefficient a b 0 * t ^ 0)) = 0 := by
      simp [coefficient]
    rw [hvalue]
    simp only [Finset.range_zero, Finset.sum_empty]
    exact hasDerivAt_const t (0 : ℝ)
  | succ K ih =>
    have hone : 0 < 1 - t := by linarith
    have hdenominator : a + 1 + (K : ℝ) ≠ 0 :=
      (by linarith [Nat.cast_nonneg (α := ℝ) K] : (0 : ℝ) < a + 1 + K).ne'
    have hsum : HasDerivAt
        (fun t : ℝ => ∑ k ∈ Finset.range K, coefficient a b k * (t ^ (a + k) * (1 - t) ^ b) +
          coefficient a b K * (t ^ (a + K) * (1 - t) ^ b))
        (t ^ (a - 1) * ((1 - t) ^ (b - 1) * (a - (a + K) * coefficient a b K * t ^ K)) +
          coefficient a b K * (t ^ (a + K) * (1 - t) ^ b * ((a + K) / t - b / (1 - t)))) t :=
      ih.add ((hasDerivAt_weight (a + K) b ht0 ht1).const_mul (coefficient a b K))
    have hfun : (fun t : ℝ =>
        ∑ k ∈ Finset.range (K + 1), coefficient a b k * (t ^ (a + k) * (1 - t) ^ b)) =
        fun t : ℝ => ∑ k ∈ Finset.range K, coefficient a b k * (t ^ (a + k) * (1 - t) ^ b) +
          coefficient a b K * (t ^ (a + K) * (1 - t) ^ b) := by
      funext s
      rw [Finset.sum_range_succ]
    have hvalue : t ^ (a - 1) * ((1 - t) ^ (b - 1) *
        (a - (a + ((K + 1 : ℕ) : ℝ)) * coefficient a b (K + 1) * t ^ (K + 1))) =
        t ^ (a - 1) * ((1 - t) ^ (b - 1) * (a - (a + K) * coefficient a b K * t ^ K)) +
          coefficient a b K * (t ^ (a + K) * (1 - t) ^ b * ((a + K) / t - b / (1 - t))) := by
      rw [coefficient_succ, Real.rpow_add ht0, Real.rpow_natCast, Real.rpow_sub_one ht0.ne',
        Real.rpow_sub_one hone.ne']
      push_cast
      field_simp
      ring
    rw [hfun, hvalue]
    exact hsum

/--
**The series of the incomplete beta function, with its remainder.** For `0 < a`, `0 < b` and
`0 ≤ x < 1`, the first `K` terms times `x ^ a (1 - x) ^ b` are the integral of
`t ^ (a - 1) (1 - t) ^ (b - 1) (a - (a + K) c_K t ^ K)` over `[0, x]`.
-/
private theorem sum_eq_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (K : ℕ) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑ k ∈ Finset.range K, coefficient a b k * (x ^ (a + k) * (1 - x) ^ b) =
      ∫ t in (0 : ℝ)..x, t ^ (a - 1) *
        ((1 - t) ^ (b - 1) * (a - (a + K) * coefficient a b K * t ^ K)) := by
  have hcontinuous : ContinuousOn
      (fun t : ℝ => ∑ k ∈ Finset.range K, coefficient a b k * (t ^ (a + k) * (1 - t) ^ b))
      (Icc 0 x) := by
    refine continuousOn_finsetSum _ fun k _ => ?_
    have hexponent : (0 : ℝ) ≤ a + k := by positivity
    exact continuousOn_const.mul (((Real.continuous_rpow_const hexponent).continuousOn).mul
      (ContinuousOn.rpow_const (by fun_prop) fun t _ => Or.inr hb.le))
  have hintegrable := intervalIntegrable_rpow_mul ha hx0
    (g := fun t : ℝ => (1 - t) ^ (b - 1) * (a - (a + K) * coefficient a b K * t ^ K))
    ((continuousOn_one_sub_rpow (b - 1) hx1).mul (by fun_prop))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx0 hcontinuous
    (fun t ht => hasDerivAt_partial ha b K ht.1 (ht.2.trans hx1)) hintegrable]
  have hzero : ∀ k ∈ Finset.range K,
      coefficient a b k * ((0 : ℝ) ^ (a + k) * (1 - 0) ^ b) = 0 := by
    intro k _
    rw [Real.zero_rpow (by positivity), zero_mul, mul_zero]
  rw [Finset.sum_eq_zero hzero, sub_zero]

/-- For `0 < a`, `0 < b` and `0 < x < 1`, the first `K` terms of the series are at most
`a B / w` and at least `(a - (a + K) c_K x ^ K) B / w`, with the integral `B` over `[0, x]` and
the weight `w = x ^ a (1 - x) ^ b`. -/
private theorem sum_betaincTerm_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (K : ℕ) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    (a - (a + K) * coefficient a b K * x ^ K) *
        (∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)) / (x ^ a * (1 - x) ^ b) ≤
        ∑ k ∈ Finset.range K, betaincTerm a b x k ∧
      ∑ k ∈ Finset.range K, betaincTerm a b x k ≤
        a * (∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)) / (x ^ a * (1 - x) ^ b) := by
  have hweight : 0 < x ^ a * (1 - x) ^ b :=
    mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos (by linarith) _)
  have hfactor : 0 ≤ (a + K) * coefficient a b K :=
    mul_nonneg (by positivity) (coefficient_pos ha hb K).le
  have hmain := intervalIntegrable_integrand ha b hx0.le hx1
  have hpower := intervalIntegrable_rpow_mul ha hx0.le
    (g := fun t : ℝ => (1 - t) ^ (b - 1) * t ^ K)
    ((continuousOn_one_sub_rpow (b - 1) hx1).mul (by fun_prop))
  have hsplit : ∫ t in (0 : ℝ)..x, t ^ (a - 1) *
      ((1 - t) ^ (b - 1) * (a - (a + K) * coefficient a b K * t ^ K)) =
      a * (∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)) -
        (a + K) * coefficient a b K *
          ∫ t in (0 : ℝ)..x, t ^ (a - 1) * ((1 - t) ^ (b - 1) * t ^ K) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hmain.const_mul a) (hpower.const_mul _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..x, t ^ (a - 1) * ((1 - t) ^ (b - 1) * t ^ K) :=
    intervalIntegral.integral_nonneg hx0.le fun t ht =>
      mul_nonneg (Real.rpow_nonneg ht.1 _)
        (mul_nonneg (Real.rpow_nonneg (by linarith [ht.2]) _) (pow_nonneg ht.1 K))
  have hle : ∫ t in (0 : ℝ)..x, t ^ (a - 1) * ((1 - t) ^ (b - 1) * t ^ K) ≤
      x ^ K * ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hx0.le hpower (hmain.const_mul _) fun t ht => ?_
    have hbase : 0 ≤ t ^ (a - 1) * (1 - t) ^ (b - 1) :=
      mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (by linarith [ht.2]) _)
    have hpow : t ^ K ≤ x ^ K := pow_le_pow_left₀ ht.1 ht.2 K
    calc t ^ (a - 1) * ((1 - t) ^ (b - 1) * t ^ K)
        = t ^ (a - 1) * (1 - t) ^ (b - 1) * t ^ K := by ring
      _ ≤ t ^ (a - 1) * (1 - t) ^ (b - 1) * x ^ K := mul_le_mul_of_nonneg_left hpow hbase
      _ = x ^ K * (t ^ (a - 1) * (1 - t) ^ (b - 1)) := by ring
  have hsum : ∑ k ∈ Finset.range K, betaincTerm a b x k * (x ^ a * (1 - x) ^ b) =
      ∑ k ∈ Finset.range K, coefficient a b k * (x ^ (a + k) * (1 - x) ^ b) :=
    Finset.sum_congr rfl fun k _ => by
      rw [betaincTerm_eq, Real.rpow_add hx0, Real.rpow_natCast]
      ring
  have hidentity : (∑ k ∈ Finset.range K, betaincTerm a b x k) * (x ^ a * (1 - x) ^ b) =
      a * (∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)) -
        (a + K) * coefficient a b K *
          ∫ t in (0 : ℝ)..x, t ^ (a - 1) * ((1 - t) ^ (b - 1) * t ^ K) := by
    rw [Finset.sum_mul, hsum, sum_eq_integral ha hb K hx0.le hx1, hsplit]
  have hupper := mul_le_mul_of_nonneg_left hle hfactor
  have hlower := mul_nonneg hfactor hnonneg
  constructor
  · rw [div_le_iff₀ hweight, hidentity]
    linarith
  · rw [le_div_iff₀ hweight, hidentity]
    linarith

/-- For `0 < a`, `0 < b` and `0 ≤ x < 1`, `(a + K) c_K x ^ K` tends to zero: the ratio of its
consecutive values tends to `x`. -/
private theorem tendsto_remainder {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < 1) :
    Tendsto (fun K : ℕ => (a + K) * coefficient a b K * x ^ K) atTop (𝓝 0) := by
  refine (summable_of_ratio_norm_eventually_le (r := (1 + x) / 2) (by linarith)
    (eventually_atTop.mpr ⟨⌈2 * x * b / (1 - x)⌉₊, fun K hK => ?_⟩)).tendsto_atTop_zero
  have hcoefficient := (coefficient_pos ha hb K).le
  have hcast : 2 * x * b / (1 - x) ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hK)
  have hgap : 0 < 1 - x := by linarith
  have hbound : x * b ≤ (1 - x) / 2 * (a + K) := by
    rw [div_le_iff₀ hgap] at hcast
    nlinarith
  have hpositive : (0 : ℝ) < a + K := by positivity
  have hdenominator : a + 1 + (K : ℝ) ≠ 0 := by positivity
  have hnext : (a + ((K + 1 : ℕ) : ℝ)) * coefficient a b (K + 1) * x ^ (K + 1) =
      x * (a + b + K) / (a + K) * ((a + K) * coefficient a b K * x ^ K) := by
    rw [coefficient_succ]
    push_cast
    field_simp
    ring
  have hratio : x * (a + b + K) / (a + K) ≤ (1 + x) / 2 := by
    rw [div_le_iff₀ hpositive]
    nlinarith
  have hvalue : 0 ≤ (a + K) * coefficient a b K * x ^ K := by positivity
  rw [hnext, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hvalue,
    abs_of_nonneg (mul_nonneg (by positivity) hvalue)]
  exact mul_le_mul_of_nonneg_right hratio hvalue

/--
**The series of the incomplete beta function** (DLMF 8.17.8). For `0 < a`, `0 < b` and
`0 < x < 1`, the series with the terms `betaincTerm a b x k` sums to
`a ∫₀ˣ t ^ (a - 1) (1 - t) ^ (b - 1) dt / (x ^ a (1 - x) ^ b)`.
-/
theorem hasSum_betaincTerm {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (betaincTerm a b x)
      (a * (∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)) / (x ^ a * (1 - x) ^ b)) := by
  have hterm : ∀ k : ℕ, 0 ≤ betaincTerm a b x k := fun k =>
    Finset.prod_nonneg fun j _ => by positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hterm]
  have hlower : Tendsto (fun K : ℕ => (a - (a + K) * coefficient a b K * x ^ K) *
      (∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)) / (x ^ a * (1 - x) ^ b)) atTop
      (𝓝 (a * (∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)) /
        (x ^ a * (1 - x) ^ b))) := by
    have h := ((tendsto_const_nhds (x := a)).sub (tendsto_remainder ha hb hx0.le hx1)).mul_const
      ((∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)) / (x ^ a * (1 - x) ^ b))
    rw [sub_zero] at h
    simpa only [mul_div_assoc] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds
    (fun K => (sum_betaincTerm_bounds ha hb K hx0 hx1).1)
    (fun K => (sum_betaincTerm_bounds ha hb K hx0 hx1).2)

/--
**The form of the incomplete beta function that is evaluated.** For `0 < a`, `0 < b` and
`0 < x < 1`, `I_x (a, b)` is `exp (a log x + b log (1 - x) + lgamma (a + b) - lgamma (a + 1) -
lgamma b)` times the sum of the series with the terms `betaincTerm a b x k`.
-/
theorem betainc_eq_exp_mul {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx0 : 0 < x) (hx1 : x < 1)
    {sum : ℝ} (hsum : HasSum (betaincTerm a b x) sum) :
    betainc a b x =
      exp (a * log x + b * log (1 - x) + lgamma (a + b) - lgamma (a + 1) - lgamma b) * sum := by
  have := Real.Gamma_pos_of_pos ha
  have hgamma_b := Real.Gamma_pos_of_pos hb
  have hgamma_ab := Real.Gamma_pos_of_pos (add_pos ha hb)
  have hgamma_a1 := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < a + 1)
  have hone : 0 < 1 - x := by linarith
  have : 0 < x ^ a * (1 - x) ^ b :=
    mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos hone _)
  have hexp : exp (a * log x + b * log (1 - x) + lgamma (a + b) - lgamma (a + 1) - lgamma b) =
      x ^ a * (1 - x) ^ b * Real.Gamma (a + b) / (Real.Gamma (a + 1) * Real.Gamma b) := by
    rw [lgamma, lgamma, lgamma, Real.exp_sub, Real.exp_sub, Real.exp_add, Real.exp_add,
      Real.exp_log hgamma_ab, Real.exp_log hgamma_a1, Real.exp_log hgamma_b,
      Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hone, mul_comm (log x), mul_comm (log (1 - x))]
    field_simp
  rw [hsum.unique (hasSum_betaincTerm ha hb hx0 hx1), hexp, betainc, ProbabilityTheory.beta,
    Real.Gamma_add_one ha.ne']
  field_simp

/-! ## Whole-number parameters -/

/-- For natural `m` and `n`, the polynomial `t ^ (m + 1) ∑_{k ≤ n} C(m + k, k) (1 - t) ^ k` has
the derivative `(n + 1) C(m + n + 1, n + 1) t ^ m (1 - t) ^ n`. -/
private theorem hasDerivAt_betaincNat (m n : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ (m + 1) *
        ∑ k ∈ Finset.range (n + 1), ((m + k).choose k : ℝ) * (1 - t) ^ k)
      ((n + 1 : ℝ) * ((m + (n + 1)).choose (n + 1) : ℝ) * (t ^ m * (1 - t) ^ n)) t := by
  induction n with
  | zero =>
    refine (hasDerivAt_pow (m + 1) t).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
    · exact Filter.Eventually.of_forall fun s => by simp
    · simp
  | succ n ih =>
    have hright : HasDerivAt (fun t : ℝ => (1 - t) ^ (n + 1))
        ((n + 1 : ℕ) * (1 - t) ^ (n + 1 - 1) * -1) t :=
      ((hasDerivAt_id' t).const_sub 1).fun_pow (n + 1)
    have hterm := ((hasDerivAt_pow (m + 1) t).mul hright).const_mul
      ((m + (n + 1)).choose (n + 1) : ℝ)
    have hfun : (fun t : ℝ => t ^ (m + 1) *
        ∑ k ∈ Finset.range (n + 1 + 1), ((m + k).choose k : ℝ) * (1 - t) ^ k) =
        fun t => t ^ (m + 1) * ∑ k ∈ Finset.range (n + 1), ((m + k).choose k : ℝ) * (1 - t) ^ k +
          ((m + (n + 1)).choose (n + 1) : ℝ) * (t ^ (m + 1) * (1 - t) ^ (n + 1)) := by
      funext s
      rw [Finset.sum_range_succ]
      ring
    have hchoose : ((m + (n + 1 + 1)).choose (n + 1 + 1) : ℝ) * (n + 1 + 1 : ℝ) =
        (m + (n + 1) + 1 : ℝ) * ((m + (n + 1)).choose (n + 1) : ℝ) := by
      have h := Nat.add_one_mul_choose_eq (m + (n + 1)) (n + 1)
      rw [show m + (n + 1) + 1 = m + (n + 1 + 1) by omega] at h
      exact_mod_cast h.symm
    rw [hfun]
    refine (ih.add hterm).congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    push_cast at hchoose ⊢
    linear_combination (-(t ^ m * (1 - t) ^ (n + 1))) * hchoose

/--
**The incomplete beta function at whole-number parameters.** For natural `m ≥ 1` and `n ≥ 1`
and every real `x`, `I_x (m, n) = x ^ m ∑_{k < n} C(m - 1 + k, k) (1 - x) ^ k`: a polynomial in
`x` with natural coefficients.
-/
theorem betainc_natCast {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (x : ℝ) :
    betainc m n x = x ^ m * ∑ k ∈ Finset.range n, ((m - 1 + k).choose k : ℝ) * (1 - x) ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hchoose : ((m + (n + 1)).choose (n + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hintegrand : ∀ t : ℝ, t ^ (((m + 1 : ℕ) : ℝ) - 1) * (1 - t) ^ (((n + 1 : ℕ) : ℝ) - 1) =
      t ^ m * (1 - t) ^ n := fun t => by
    rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
      show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by push_cast; ring, Real.rpow_natCast,
      Real.rpow_natCast]
  have hintegral : ∀ y : ℝ,
      ∫ t in (0 : ℝ)..y, t ^ (((m + 1 : ℕ) : ℝ) - 1) * (1 - t) ^ (((n + 1 : ℕ) : ℝ) - 1) =
        y ^ (m + 1) * (∑ k ∈ Finset.range (n + 1), ((m + k).choose k : ℝ) * (1 - y) ^ k) /
          ((n + 1 : ℝ) * ((m + (n + 1)).choose (n + 1) : ℝ)) := fun y => by
    simp_rw [hintegrand]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => t ^ (m + 1) *
        (∑ k ∈ Finset.range (n + 1), ((m + k).choose k : ℝ) * (1 - t) ^ k) /
          ((n + 1 : ℝ) * ((m + (n + 1)).choose (n + 1) : ℝ)))
      (fun t _ => ((hasDerivAt_betaincNat m n t).div_const _).congr_deriv
        (by field_simp))
      ((by fun_prop : Continuous fun t : ℝ => t ^ m * (1 - t) ^ n).intervalIntegrable 0 y)]
    simp
  have hbeta := integral_beta (a := ((m + 1 : ℕ) : ℝ)) (b := ((n + 1 : ℕ) : ℝ)) (by positivity)
    (by positivity)
  rw [hintegral] at hbeta
  rw [betainc, hintegral, ← hbeta]
  simp [Finset.sum_range_succ']
  field_simp

/-! ## How the function changes with its arguments -/

/-- The integrand of the beta function is integrable on `(0, x]` for `0 < a`, `0 < b` and
`0 ≤ x ≤ 1`. -/
private theorem integrableOn_integrand {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) (Ioc 0 x) := by
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hx0).mp ?_
  rcases hx1.eq_or_lt with rfl | hlt
  · exact intervalIntegrable_integrand_unit ha hb
  · exact intervalIntegrable_integrand ha b hx0 hlt

/-- The integral of the integrand over `[0, x]` is at most `B (a, b)`. -/
private theorem integral_integrand_le_beta {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1) ≤ ProbabilityTheory.beta a b := by
  have h := betainc_le_one ha hb hx0 hx1
  rwa [betainc, div_le_one (ProbabilityTheory.beta_pos ha hb)] at h

/-- The integral of the integrand over `[0, x]` changes slowly in `a`. -/
private theorem abs_integral_integrand_sub_le {a a' b x : ℝ} (ha : 0 < a) (ha' : 0 < a')
    (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |(∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)) -
        ∫ t in (0 : ℝ)..x, t ^ (a' - 1) * (1 - t) ^ (b - 1)| ≤
      |a - a'| * (2 / min a a') *
        (ProbabilityTheory.beta (min a a' / 2) b +
          ProbabilityTheory.beta (max a a' + min a a' / 2) b) := by
  have hm : 0 < min a a' := lt_min ha ha'
  have hM : min a a' ≤ max a a' := min_le_max
  have h := abs_integral_rpow_mul_sub_le (μ := volume.restrict (Ioc 0 x))
    (w := fun t : ℝ => (1 - t) ^ (b - 1)) ha ha'
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ht.1))
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht =>
      Real.rpow_nonneg (by linarith [ht.2]) _))
    (fun c hc => integrableOn_integrand hc hb hx0 hx1)
  simp only [← intervalIntegral.integral_of_le hx0] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add
    (integral_integrand_le_beta (by linarith) hb hx0 hx1)
    (integral_integrand_le_beta (by linarith) hb hx0 hx1)) (by positivity))

/-- A bound of the change of `I_x (a, b)` per unit of its first parameter between `a` and `a'`,
for every `x` (`abs_betainc_sub_betainc_left_le`):
`4 / m (B (m / 2, b) + B (M + m / 2, b)) / B (a, b)` for the smaller `m` and the larger `M` of
the two. -/
def betaincShapeSlope (a a' b : ℝ) : ℝ :=
  4 / min a a' * (ProbabilityTheory.beta (min a a' / 2) b +
    ProbabilityTheory.beta (max a a' + min a a' / 2) b) / ProbabilityTheory.beta a b

/-- The bound is not negative at positive parameters. -/
theorem betaincShapeSlope_nonneg {a a' b : ℝ} (ha : 0 < a) (ha' : 0 < a') (hb : 0 < b) :
    0 ≤ betaincShapeSlope a a' b := by
  have hm : 0 < min a a' := lt_min ha ha'
  have hM : min a a' ≤ max a a' := min_le_max
  have : 0 < ProbabilityTheory.beta (min a a' / 2) b :=
    ProbabilityTheory.beta_pos (by linarith) hb
  have : 0 < ProbabilityTheory.beta (max a a' + min a a' / 2) b :=
    ProbabilityTheory.beta_pos (by linarith) hb
  have : 0 < ProbabilityTheory.beta a b := ProbabilityTheory.beta_pos ha hb
  rw [betaincShapeSlope]
  positivity

/--
**`I_x (a, b)` changes slowly in its first parameter.** For positive `a`, `a'` and `b` and
`0 ≤ x ≤ 1`, `|I_x (a, b) - I_x (a', b)| ≤ betaincShapeSlope a a' b * |a - a'|`, uniformly
in `x`.
-/
theorem abs_betainc_sub_betainc_left_le {a a' b x : ℝ} (ha : 0 < a) (ha' : 0 < a') (hb : 0 < b)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |betainc a b x - betainc a' b x| ≤ betaincShapeSlope a a' b * |a - a'| := by
  have hbeta := ProbabilityTheory.beta_pos ha hb
  have hnumerator := abs_integral_integrand_sub_le ha ha' hb hx0 hx1
  have hdenominator := abs_integral_integrand_sub_le ha ha' hb zero_le_one le_rfl
  rw [integral_beta ha hb, integral_beta ha' hb] at hdenominator
  refine (abs_div_sub_div_le_of_le_one
    (u := ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)) hbeta
    (ProbabilityTheory.beta_pos ha' hb).ne' (betainc_nonneg ha' hb hx0 hx1)
    (betainc_le_one ha' hb hx0 hx1)).trans ?_
  rw [betaincShapeSlope, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hbeta]
  calc _ ≤ |a - a'| * (2 / min a a') *
          (ProbabilityTheory.beta (min a a' / 2) b +
            ProbabilityTheory.beta (max a a' + min a a' / 2) b) +
        |a - a'| * (2 / min a a') *
          (ProbabilityTheory.beta (min a a' / 2) b +
            ProbabilityTheory.beta (max a a' + min a a' / 2) b) :=
        add_le_add hnumerator hdenominator
    _ = 4 / min a a' * (ProbabilityTheory.beta (min a a' / 2) b +
          ProbabilityTheory.beta (max a a' + min a a' / 2) b) * |a - a'| := by ring

/-- `I_x (a, b)` changes slowly in its second parameter: the reflection carries it to the first
one. -/
theorem abs_betainc_sub_betainc_middle_le {a b b' x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hb' : 0 < b') (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |betainc a b x - betainc a b' x| ≤ betaincShapeSlope b b' a * |b - b'| := by
  have h := abs_betainc_sub_betainc_left_le hb hb' ha (x := 1 - x) (by linarith) (by linarith)
  have hreflect := betainc_add_betainc ha hb hx0 hx1
  have hreflect' := betainc_add_betainc ha hb' hx0 hx1
  rw [show betainc a b x - betainc a b' x =
    -(betainc b a (1 - x) - betainc b' a (1 - x)) by linarith, abs_neg]
  exact h

/-- **The density of the beta distribution.** For positive `a` and `b` and `0 < x < 1`,
`fun t => betainc a b t` has the derivative `x ^ (a - 1) (1 - x) ^ (b - 1) / B (a, b)` at `x`. -/
theorem hasDerivAt_betainc_right {a b x : ℝ} (ha : 0 < a) (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun t : ℝ => betainc a b t)
      (x ^ (a - 1) * (1 - x) ^ (b - 1) / ProbabilityTheory.beta a b) x := by
  have hcontinuousOn : ContinuousOn (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) (Ioo 0 1) :=
    ContinuousOn.mul
      (fun t ht => (Real.continuousAt_rpow_const t (a - 1)
        (Or.inl (ne_of_gt ht.1))).continuousWithinAt)
      (ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl (by linarith [ht.2]))
  exact (intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_integrand ha b hx0.le hx1)
    (hcontinuousOn.stronglyMeasurableAtFilter isOpen_Ioo x ⟨hx0, hx1⟩)
    (hcontinuousOn.continuousAt (Ioo_mem_nhds hx0 hx1))).div_const _

/--
**`I_x (a, b)` changes slowly in `x`.** For positive `a` and `b` and `x`, `x'` in `(0, 1)`,
`|I_x (a, b) - I_x' (a, b)| ≤ max (x ^ (a - 1)) (x' ^ (a - 1)) *
  max ((1 - x) ^ (b - 1)) ((1 - x') ^ (b - 1)) / B (a, b) * |x - x'|`.
-/
theorem abs_betainc_sub_betainc_right_le {a b x x' : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x ∧ x < 1) (hx' : 0 < x' ∧ x' < 1) :
    |betainc a b x - betainc a b x'| ≤
      max (x ^ (a - 1)) (x' ^ (a - 1)) * max ((1 - x) ^ (b - 1)) ((1 - x') ^ (b - 1)) /
        ProbabilityTheory.beta a b * |x - x'| := by
  have hbeta := ProbabilityTheory.beta_pos ha hb
  have hlow : 0 < min x x' := lt_min hx.1 hx'.1
  have hhigh : max x x' < 1 := max_lt hx.2 hx'.2
  have hbound : ∀ t ∈ Icc (min x x') (max x x'), |deriv (fun t : ℝ => betainc a b t) t| ≤
      max (x ^ (a - 1)) (x' ^ (a - 1)) * max ((1 - x) ^ (b - 1)) ((1 - x') ^ (b - 1)) /
        ProbabilityTheory.beta a b := by
    intro t ht
    have ht0 : 0 < t := hlow.trans_le ht.1
    have ht1 : t < 1 := ht.2.trans_lt hhigh
    rw [(hasDerivAt_betainc_right ha ht0 ht1).deriv, abs_div, abs_of_pos hbeta, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos ht0 _),
      abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
    refine div_le_div_of_nonneg_right ?_ hbeta.le
    have hleft := rpow_le_max_of_mem_Icc hlow ht (a - 1)
    have hright := rpow_le_max_of_mem_Icc (lo := 1 - max x x') (hi := 1 - min x x')
      (by linarith) (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (b - 1)
    have hends : max (min x x' ^ (a - 1)) (max x x' ^ (a - 1)) =
        max (x ^ (a - 1)) (x' ^ (a - 1)) := by
      rcases le_total x x' with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, max_comm]
    have hends' : max ((1 - max x x') ^ (b - 1)) ((1 - min x x') ^ (b - 1)) =
        max ((1 - x) ^ (b - 1)) ((1 - x') ^ (b - 1)) := by
      rcases le_total x x' with h | h
      · rw [min_eq_left h, max_eq_right h, max_comm]
      · rw [min_eq_right h, max_eq_left h]
    rw [hends] at hleft
    rw [hends'] at hright
    exact mul_le_mul hleft hright (Real.rpow_nonneg (by linarith) _)
      (le_max_of_le_left (Real.rpow_nonneg hx.1.le _))
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (s := Icc (min x x') (max x x')) (f := fun t : ℝ => betainc a b t)
    (fun t ht => (hasDerivAt_betainc_right ha (hlow.trans_le ht.1)
      (ht.2.trans_lt hhigh)).differentiableAt)
    (fun t ht => by simpa only [Real.norm_eq_abs] using hbound t ht) (convex_Icc _ _)
    (mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩)
    (mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩)
  simpa only [Real.norm_eq_abs] using h

/--
**`I_x (a, b)` changes slowly in its three arguments.** For positive parameters and `x`, `x'`
in `(0, 1)`, the difference of `I_x (a, b)` and `I_x' (a', b')` is at most
`betaincShapeSlope a a' b |a - a'| + betaincShapeSlope b b' a' |b - b'|` plus the bound of
`abs_betainc_sub_betainc_right_le` at `a'` and `b'`.
-/
theorem abs_betainc_sub_betainc_le {a a' b b' x x' : ℝ} (ha : 0 < a) (ha' : 0 < a')
    (hb : 0 < b) (hb' : 0 < b') (hx : 0 < x ∧ x < 1) (hx' : 0 < x' ∧ x' < 1) :
    |betainc a b x - betainc a' b' x'| ≤
      betaincShapeSlope a a' b * |a - a'| + betaincShapeSlope b b' a' * |b - b'| +
        max (x ^ (a' - 1)) (x' ^ (a' - 1)) * max ((1 - x) ^ (b' - 1)) ((1 - x') ^ (b' - 1)) /
          ProbabilityTheory.beta a' b' * |x - x'| := by
  have hfirst := abs_betainc_sub_betainc_left_le ha ha' hb hx.1.le hx.2.le
  have hsecond := abs_betainc_sub_betainc_middle_le ha' hb hb' hx.1.le hx.2.le
  have hthird := abs_betainc_sub_betainc_right_le ha' hb' hx hx'
  have htriangle : |betainc a b x - betainc a' b' x'| ≤
      |betainc a b x - betainc a' b x| + |betainc a' b x - betainc a' b' x| +
        |betainc a' b' x - betainc a' b' x'| := by
    have h₁ := abs_sub_le (betainc a b x) (betainc a' b x) (betainc a' b' x')
    have h₂ := abs_sub_le (betainc a' b x) (betainc a' b' x) (betainc a' b' x')
    linarith
  linarith

end FloatLib.Numerics
