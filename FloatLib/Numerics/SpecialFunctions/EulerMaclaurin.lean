/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.NumberTheory.ZetaValues

/-!
# The Euler–Maclaurin formula with its remainder

A sum `∑ f (N + i)` over consecutive integers is the integral of `f`, half the end values, a
correction from the odd derivatives at the ends with Bernoulli numbers, and a remainder that is
an integral of the last derivative against a Bernoulli polynomial. With a bound on that
polynomial, the remainder is at most a constant times the integral of the last derivative. This
is what makes a slowly convergent series, such as that of the Hurwitz zeta function, into a
fast rational evaluation with a rigorous bound.

The function comes with its derivatives as a chain `F 0 = f`, `F 1 = f'`, `F 2 = f''`, and so on.

## Main statements

* `integral_eq_sum_bernoulliFun_add`: on one interval `[n, n + 1]`, `∫ F 0` is the boundary
  terms `(-1) ^ j / (j + 1)! (B_{j+1}(1) F j (n + 1) - B_{j+1}(0) F j n)` for `j < m`, plus
  `(-1) ^ m / m ! ∫ F m (t) B_m (t - n) dt`, with Mathlib's Bernoulli polynomials `bernoulliFun`.
* `sum_eq_integral_add`: summed over `L` consecutive intervals from the natural `N`, where the
  boundary terms telescope ([DLMF 2.10.1](https://dlmf.nist.gov/2.10.E1)).
* `abs_bernoulliFun_two_mul_le`: `|B_{2k}(x)| ≤ 4 (2 k)! / (2 π) ^ (2 k)` on `[0, 1]`, from the
  Fourier series of the Bernoulli polynomials.
* `abs_remainder_le`: so the remainder of even order `2 k` is at most
  `4 (2 k)! / (2 π) ^ (2 k)` times the integral of `|F (2 k)|`.
* `integral_eq_sum_bernoulliFun_add_of_lt`, `sum_eq_integral_add_of_le`,
  `abs_remainder_le_of_continuousOn`: the same statements for a finite chain of derivatives, up
  to the order of the formula, with a continuous last member. The statements above are their
  cases for a chain of every order.

## References

* NIST Digital Library of Mathematical Functions, §2.10(i) and §24.8(i):
  https://dlmf.nist.gov/2.10
-/

@[expose] public section

open MeasureTheory Set
open scoped Nat

namespace FloatLib.Numerics

variable {F : ℕ → ℝ → ℝ}

/-- The Bernoulli polynomials are continuous. -/
theorem continuous_bernoulliFun (m : ℕ) : Continuous (bernoulliFun m) :=
  _root_.continuous_bernoulliFun m

/-- The Bernoulli polynomial of the next degree, shifted and divided by its degree, has the
shifted Bernoulli polynomial as its derivative. -/
private theorem hasDerivAt_bernoulliFun_sub (m : ℕ) (n t : ℝ) :
    HasDerivAt (fun t : ℝ => bernoulliFun (m + 1) (t - n) / ((m : ℝ) + 1))
      (bernoulliFun m (t - n)) t := by
  have hinner : HasDerivAt (fun t : ℝ => t - n) 1 t := (hasDerivAt_id t).sub_const n
  have h := ((hasDerivAt_bernoulliFun (m + 1) (t - n)).comp t hinner).div_const ((m : ℝ) + 1)
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hvalue : ((m + 1 : ℕ) : ℝ) * bernoulliFun (m + 1 - 1) (t - n) * 1 / ((m : ℝ) + 1) =
      bernoulliFun m (t - n) := by
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp
  rw [hvalue] at h
  exact h

/--
**The Euler–Maclaurin formula on one interval, of a finite order.** For a function `F 0` with
the derivatives `F 1`, …, `F m` on `[n, n + 1]`, the last one continuous there, the integral of
`F 0` is the boundary terms up to the order `m` plus `(-1) ^ m / m !` times the integral of
`F m` against the Bernoulli polynomial `B_m (t - n)`.
-/
theorem integral_eq_sum_bernoulliFun_add_of_lt (n : ℝ) (m : ℕ)
    (hF : ∀ j < m, ∀ t ∈ Icc n (n + 1), HasDerivAt (F j) (F (j + 1) t) t)
    (hcontinuous : ContinuousOn (F m) (Icc n (n + 1))) :
    ∫ t in n..(n + 1), F 0 t =
      (∑ j ∈ Finset.range m, (-1) ^ j / ((j + 1)! : ℝ) *
          (bernoulliFun (j + 1) 1 * F j (n + 1) - bernoulliFun (j + 1) 0 * F j n)) +
        (-1) ^ m / (m ! : ℝ) * ∫ t in n..(n + 1), F m t * bernoulliFun m (t - n) := by
  have hle : n ≤ n + 1 := by linarith
  induction m with
  | zero => simp
  | succ m ih =>
    have ih := ih (fun j hj => hF j (Nat.lt_succ_of_lt hj)) fun t ht =>
      (hF m (Nat.lt_succ_self m) t ht).continuousAt.continuousWithinAt
    have hlast : ContinuousOn (F (m + 1)) (uIcc n (n + 1)) := by rwa [uIcc_of_le hle]
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := n) (b := n + 1)
      (u := F m) (u' := F (m + 1))
      (v := fun t : ℝ => bernoulliFun (m + 1) (t - n) / ((m : ℝ) + 1))
      (v' := fun t : ℝ => bernoulliFun m (t - n))
      (fun t ht => hF m (Nat.lt_succ_self m) t (by rwa [uIcc_of_le hle] at ht))
      (fun t _ => hasDerivAt_bernoulliFun_sub m n t)
      hlast.intervalIntegrable
      (((continuous_bernoulliFun m).comp (continuous_id.sub continuous_const)).intervalIntegrable
        _ _)
    have hfactor : ∫ t in n..(n + 1), F (m + 1) t * (bernoulliFun (m + 1) (t - n) / ((m : ℝ) + 1)) =
        (∫ t in n..(n + 1), F (m + 1) t * bernoulliFun (m + 1) (t - n)) / ((m : ℝ) + 1) := by
      rw [← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun t _ => ?_
      exact (mul_div_assoc _ _ _).symm
    have hfactorial : (((m + 1)! : ℕ) : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hfact : ((m ! : ℕ) : ℝ) ≠ 0 := by positivity
    rw [ih, hparts, hfactor, Finset.sum_range_succ, hfactorial, add_sub_cancel_left, sub_self,
      pow_succ]
    field_simp
    ring

/--
**The Euler–Maclaurin formula on one interval.** For a function `F 0` with the derivatives
`F 1`, `F 2`, … on `[n, n + 1]`, the integral of `F 0` is the boundary terms up to the order `m`
plus `(-1) ^ m / m !` times the integral of `F m` against the Bernoulli polynomial `B_m (t - n)`.
-/
theorem integral_eq_sum_bernoulliFun_add (n : ℝ) (m : ℕ)
    (hF : ∀ j, ∀ t ∈ Icc n (n + 1), HasDerivAt (F j) (F (j + 1) t) t) :
    ∫ t in n..(n + 1), F 0 t =
      (∑ j ∈ Finset.range m, (-1) ^ j / ((j + 1)! : ℝ) *
          (bernoulliFun (j + 1) 1 * F j (n + 1) - bernoulliFun (j + 1) 0 * F j n)) +
        (-1) ^ m / (m ! : ℝ) * ∫ t in n..(n + 1), F m t * bernoulliFun m (t - n) :=
  integral_eq_sum_bernoulliFun_add_of_lt n m (fun j _ => hF j) fun t ht =>
    (hF m t ht).continuousAt.continuousWithinAt

/-- The remainder of the Euler–Maclaurin formula of order `m` for the sum of `L` values from the
natural `N`: the integrals of `F m` against the Bernoulli polynomial of each unit interval. -/
noncomputable def remainder (F : ℕ → ℝ → ℝ) (N L m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range L, ∫ t in ((N + i : ℕ) : ℝ)..((N + i : ℕ) : ℝ) + 1,
    F m t * bernoulliFun m (t - ((N + i : ℕ) : ℝ))

/--
**The Euler–Maclaurin formula of a finite order.** For a function `F 0` with the derivatives
`F 1`, …, `F (m + 1)` on `[N, N + L]`, the last one continuous there, the sum of `F 0` at the
`L` integers from `N` is its integral, half the difference of its end values, the corrections
`(-1) ^ j B_{j+2} / (j + 2)!` times the differences of `F (j + 1)` at the ends for `j < m`, and
the remainder of order `m + 1`.
-/
theorem sum_eq_integral_add_of_le (N L m : ℕ)
    (hF : ∀ j ≤ m, ∀ t ∈ Icc (N : ℝ) ((N + L : ℕ) : ℝ), HasDerivAt (F j) (F (j + 1) t) t)
    (hcontinuous : ContinuousOn (F (m + 1)) (Icc (N : ℝ) ((N + L : ℕ) : ℝ))) :
    ∑ i ∈ Finset.range L, F 0 ((N + i : ℕ) : ℝ) =
      (∫ t in (N : ℝ)..((N + L : ℕ) : ℝ), F 0 t) +
        (F 0 (N : ℝ) - F 0 ((N + L : ℕ) : ℝ)) / 2 +
        (∑ j ∈ Finset.range m, (-1) ^ j * (bernoulli (j + 2) : ℝ) / ((j + 2)! : ℝ) *
          (F (j + 1) ((N + L : ℕ) : ℝ) - F (j + 1) (N : ℝ))) +
        (-1) ^ m / ((m + 1)! : ℝ) * remainder F N L (m + 1) := by
  have hsubset : ∀ i, i < L → Icc ((N + i : ℕ) : ℝ) (((N + i : ℕ) : ℝ) + 1) ⊆
      Icc (N : ℝ) ((N + L : ℕ) : ℝ) := by
    intro i hi t ht
    refine ⟨le_trans (by exact_mod_cast Nat.le_add_right N i) ht.1, ht.2.trans ?_⟩
    have h : N + i + 1 ≤ N + L := by omega
    exact_mod_cast h
  have hsub : ∀ i, i < L → ∀ j ≤ m, ∀ t ∈ Icc ((N + i : ℕ) : ℝ) (((N + i : ℕ) : ℝ) + 1),
      HasDerivAt (F j) (F (j + 1) t) t :=
    fun i hi j hj t ht => hF j hj t (hsubset i hi ht)
  have hinterval : ∀ i ∈ Finset.range L,
      ∫ t in ((N + i : ℕ) : ℝ)..((N + i : ℕ) : ℝ) + 1, F 0 t =
        (∑ j ∈ Finset.range (m + 1), (-1) ^ j / ((j + 1)! : ℝ) *
            (bernoulliFun (j + 1) 1 * F j (((N + i : ℕ) : ℝ) + 1) -
              bernoulliFun (j + 1) 0 * F j ((N + i : ℕ) : ℝ))) +
          (-1) ^ (m + 1) / ((m + 1)! : ℝ) *
            ∫ t in ((N + i : ℕ) : ℝ)..((N + i : ℕ) : ℝ) + 1,
              F (m + 1) t * bernoulliFun (m + 1) (t - ((N + i : ℕ) : ℝ)) :=
    fun i hi => integral_eq_sum_bernoulliFun_add_of_lt _ (m + 1)
      (fun j hj => hsub i (Finset.mem_range.mp hi) j (Nat.lt_succ_iff.mp hj))
      (hcontinuous.mono (hsubset i (Finset.mem_range.mp hi)))
  have hadjacent : ∑ i ∈ Finset.range L,
      ∫ t in ((N + i : ℕ) : ℝ)..((N + i : ℕ) : ℝ) + 1, F 0 t =
        ∫ t in (N : ℝ)..((N + L : ℕ) : ℝ), F 0 t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (f := F 0) (μ := volume)
      (a := fun i : ℕ => ((N + i : ℕ) : ℝ)) (n := L) fun i hi => by
        refine ContinuousOn.intervalIntegrable fun t ht => ?_
        have hle : ((N + i : ℕ) : ℝ) ≤ ((N + (i + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_succ (N + i)
        rw [uIcc_of_le hle] at ht
        have hend : ((N + (i + 1) : ℕ) : ℝ) = ((N + i : ℕ) : ℝ) + 1 := by push_cast; ring
        exact (hsub i hi 0 (Nat.zero_le m) t ⟨ht.1, hend ▸ ht.2⟩).continuousAt.continuousWithinAt
    simp only [Nat.add_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    push_cast
    ring
  have hshift : ∀ i : ℕ, ((N + i : ℕ) : ℝ) + 1 = ((N + (i + 1) : ℕ) : ℝ) := fun i => by
    push_cast
    ring
  have htelescope : ∀ g : ℝ → ℝ, ∑ i ∈ Finset.range L,
      (g (((N + i : ℕ) : ℝ) + 1) - g ((N + i : ℕ) : ℝ)) =
        g ((N + L : ℕ) : ℝ) - g (N : ℝ) := by
    intro g
    simp only [hshift]
    rw [Finset.sum_range_sub (fun i : ℕ => g ((N + i : ℕ) : ℝ)) L]
    simp
  have hfirst : ∑ i ∈ Finset.range L,
      (bernoulliFun 1 1 * F 0 (((N + i : ℕ) : ℝ) + 1) - bernoulliFun 1 0 * F 0 ((N + i : ℕ) : ℝ)) =
        ∑ i ∈ Finset.range L, F 0 ((N + i : ℕ) : ℝ) +
          (F 0 ((N + L : ℕ) : ℝ) - F 0 (N : ℝ)) / 2 := by
    have hone : bernoulliFun 1 1 = 1 / 2 := by
      rw [bernoulliFun_eval_one, bernoulliFun_eval_zero]
      norm_num [bernoulli_one]
    have hzero : bernoulliFun 1 0 = -(1 / 2) := by
      rw [bernoulliFun_eval_zero]
      norm_num [bernoulli_one]
    have h := htelescope (F 0)
    rw [hone, hzero]
    have hsplit : ∀ i : ℕ, 1 / 2 * F 0 (((N + i : ℕ) : ℝ) + 1) - -(1 / 2) * F 0 ((N + i : ℕ) : ℝ) =
        F 0 ((N + i : ℕ) : ℝ) +
          (F 0 (((N + i : ℕ) : ℝ) + 1) - F 0 ((N + i : ℕ) : ℝ)) / 2 := fun i => by ring
    simp only [hsplit, Finset.sum_add_distrib, ← Finset.sum_div, h]
  have hhigher : ∀ j : ℕ, ∑ i ∈ Finset.range L,
      (bernoulliFun (j + 2) 1 * F (j + 1) (((N + i : ℕ) : ℝ) + 1) -
        bernoulliFun (j + 2) 0 * F (j + 1) ((N + i : ℕ) : ℝ)) =
        (bernoulli (j + 2) : ℝ) * (F (j + 1) ((N + L : ℕ) : ℝ) - F (j + 1) (N : ℝ)) := by
    intro j
    rw [bernoulliFun_endpoints_eq_of_ne_one (by omega), bernoulliFun_eval_zero,
      ← htelescope (F (j + 1)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have htotal := Finset.sum_congr rfl hinterval
  rw [hadjacent, Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_range_succ'] at htotal
  simp only [← Finset.mul_sum, hfirst, hhigher, pow_zero, zero_add, Nat.factorial_one,
    Nat.cast_one, div_one, one_mul] at htotal
  rw [remainder]
  have hsign : ∀ j : ℕ, (-1 : ℝ) ^ (j + 1) / ((j + 1 + 1)! : ℝ) *
      ((bernoulli (j + 2) : ℝ) * (F (j + 1) ((N + L : ℕ) : ℝ) - F (j + 1) (N : ℝ))) =
        -((-1) ^ j * (bernoulli (j + 2) : ℝ) / ((j + 2)! : ℝ) *
          (F (j + 1) ((N + L : ℕ) : ℝ) - F (j + 1) (N : ℝ))) := fun j => by
    rw [pow_succ]
    ring
  simp only [hsign, Finset.sum_neg_distrib] at htotal
  have hpower : (-1 : ℝ) ^ (m + 1) = -(-1) ^ m := by rw [pow_succ]; ring
  rw [hpower, neg_div, neg_mul] at htotal
  linarith

/-- The Bernoulli polynomials of even positive degree are at most `4 (2 k)! / (2 π) ^ (2 k)` in
magnitude on `[0, 1]`, by their Fourier series. -/
theorem abs_bernoulliFun_two_mul_le {k : ℕ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |bernoulliFun (2 * k) x| ≤ 4 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k) := by
  have hseries := hasSum_one_div_nat_pow_mul_cos hk hx
  have hbound := hseries.norm_le_of_bounded hasSum_zeta_two fun n => by
    rw [Real.norm_eq_abs, abs_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hk]
    · have hone : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hpower : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * k) :=
        pow_le_pow_right₀ hone (by omega)
      have hcos := Real.abs_cos_le_one (2 * Real.pi * n * x)
      have hterm : |1 / (n : ℝ) ^ (2 * k)| ≤ 1 / (n : ℝ) ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        exact one_div_le_one_div_of_le (by positivity) hpower
      calc |1 / (n : ℝ) ^ (2 * k)| * |Real.cos (2 * Real.pi * n * x)|
          ≤ 1 / (n : ℝ) ^ 2 * 1 := mul_le_mul hterm hcos (abs_nonneg _) (by positivity)
        _ = 1 / (n : ℝ) ^ 2 := mul_one _
  have hpi : Real.pi ^ 2 / 6 ≤ 2 := by
    have h := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have hvalue : ‖(-1 : ℝ) ^ (k + 1) * (2 * Real.pi) ^ (2 * k) / 2 / ((2 * k)! : ℝ) *
      bernoulliFun (2 * k) x‖ = (2 * Real.pi) ^ (2 * k) / 2 / ((2 * k)! : ℝ) *
        |bernoulliFun (2 * k) x| := by
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi) ^ (2 * k)), abs_two,
      abs_of_pos (by positivity : (0 : ℝ) < ((2 * k)! : ℝ))]
  have hscaled : (2 * Real.pi) ^ (2 * k) / 2 / ((2 * k)! : ℝ) * |bernoulliFun (2 * k) x| ≤ 2 := by
    rw [← hvalue]
    exact hbound.trans hpi
  have hpositive : (0 : ℝ) < (2 * Real.pi) ^ (2 * k) / 2 / ((2 * k)! : ℝ) := by positivity
  rw [le_div_iff₀ (by positivity)]
  have hfactorial : (0 : ℝ) < ((2 * k)! : ℝ) := by positivity
  have hpower : (0 : ℝ) < (2 * Real.pi) ^ (2 * k) := by positivity
  have hexpand : (2 * Real.pi) ^ (2 * k) / 2 / ((2 * k)! : ℝ) * |bernoulliFun (2 * k) x| =
      |bernoulliFun (2 * k) x| * (2 * Real.pi) ^ (2 * k) / (2 * ((2 * k)! : ℝ)) := by
    field_simp
  rw [hexpand, div_le_iff₀ (by positivity)] at hscaled
  linarith

/--
**The Euler–Maclaurin formula.** For a function `F 0` with the derivatives `F 1`, `F 2`, … on
`[N, N + L]` and an order `m`, the sum of `F 0` at the `L` integers from `N` is its integral,
half the difference of its end values, the corrections `(-1) ^ j B_{j+2} / (j + 2)!` times the
differences of `F (j + 1)` at the ends for `j < m`, and the remainder of order `m + 1`.
-/
theorem sum_eq_integral_add (N L m : ℕ)
    (hF : ∀ j, ∀ t ∈ Icc (N : ℝ) ((N + L : ℕ) : ℝ), HasDerivAt (F j) (F (j + 1) t) t) :
    ∑ i ∈ Finset.range L, F 0 ((N + i : ℕ) : ℝ) =
      (∫ t in (N : ℝ)..((N + L : ℕ) : ℝ), F 0 t) +
        (F 0 (N : ℝ) - F 0 ((N + L : ℕ) : ℝ)) / 2 +
        (∑ j ∈ Finset.range m, (-1) ^ j * (bernoulli (j + 2) : ℝ) / ((j + 2)! : ℝ) *
          (F (j + 1) ((N + L : ℕ) : ℝ) - F (j + 1) (N : ℝ))) +
        (-1) ^ m / ((m + 1)! : ℝ) * remainder F N L (m + 1) :=
  sum_eq_integral_add_of_le N L m (fun j _ => hF j) fun t ht =>
    (hF (m + 1) t ht).continuousAt.continuousWithinAt

/--
**The remainder of even order, for a continuous last derivative.** For a function `F (2 k)`
that is continuous on `[N, N + L]`, the remainder of the order `2 k ≥ 2` is at most
`4 (2 k)! / (2 π) ^ (2 k)` times the integral of `|F (2 k)|`.
-/
theorem abs_remainder_le_of_continuousOn (N L : ℕ) {k : ℕ} (hk : k ≠ 0)
    (hF : ContinuousOn (F (2 * k)) (Icc (N : ℝ) ((N + L : ℕ) : ℝ))) :
    |remainder F N L (2 * k)| ≤ 4 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k) *
      ∫ t in (N : ℝ)..((N + L : ℕ) : ℝ), |F (2 * k) t| := by
  have hcontinuous : ∀ i, i < L → ContinuousOn (F (2 * k))
      (uIcc ((N + i : ℕ) : ℝ) ((N + (i + 1) : ℕ) : ℝ)) := by
    intro i hi t ht
    have hle : ((N + i : ℕ) : ℝ) ≤ ((N + (i + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ (N + i)
    rw [uIcc_of_le hle] at ht
    refine (hF t ⟨?_, ?_⟩).mono fun u hu => ?_
    · exact le_trans (by exact_mod_cast Nat.le_add_right N i) ht.1
    · refine ht.2.trans ?_
      have h : N + (i + 1) ≤ N + L := by omega
      exact_mod_cast h
    · rw [uIcc_of_le hle] at hu
      refine ⟨le_trans (by exact_mod_cast Nat.le_add_right N i) hu.1, hu.2.trans ?_⟩
      have h : N + (i + 1) ≤ N + L := by omega
      exact_mod_cast h
  have hadjacent : ∑ i ∈ Finset.range L,
      ∫ t in ((N + i : ℕ) : ℝ)..((N + (i + 1) : ℕ) : ℝ), |F (2 * k) t| =
        ∫ t in (N : ℝ)..((N + L : ℕ) : ℝ), |F (2 * k) t| := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (f := fun t => |F (2 * k) t|)
      (μ := volume) (a := fun i : ℕ => ((N + i : ℕ) : ℝ)) (n := L) fun i hi =>
        ((hcontinuous i hi).abs).intervalIntegrable
    simpa only [Nat.add_zero] using h
  rw [remainder, ← hadjacent, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  have hle : ((N + i : ℕ) : ℝ) ≤ ((N + i : ℕ) : ℝ) + 1 := by linarith
  have hend : ((N + i : ℕ) : ℝ) + 1 = ((N + (i + 1) : ℕ) : ℝ) := by push_cast; ring
  have hcontinuousOn := hcontinuous i hi'
  rw [← hend] at hcontinuousOn ⊢
  have hbernoulli : Continuous fun t : ℝ => bernoulliFun (2 * k) (t - ((N + i : ℕ) : ℝ)) :=
    (continuous_bernoulliFun (2 * k)).comp (continuous_id.sub continuous_const)
  calc |∫ t in ((N + i : ℕ) : ℝ)..((N + i : ℕ) : ℝ) + 1,
          F (2 * k) t * bernoulliFun (2 * k) (t - ((N + i : ℕ) : ℝ))|
      ≤ ∫ t in ((N + i : ℕ) : ℝ)..((N + i : ℕ) : ℝ) + 1,
          |F (2 * k) t * bernoulliFun (2 * k) (t - ((N + i : ℕ) : ℝ))| :=
        intervalIntegral.abs_integral_le_integral_abs hle
    _ ≤ ∫ t in ((N + i : ℕ) : ℝ)..((N + i : ℕ) : ℝ) + 1,
          4 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k) * |F (2 * k) t| := by
        refine intervalIntegral.integral_mono_on hle
          ((hcontinuousOn.mul hbernoulli.continuousOn).abs).intervalIntegrable
          ((hcontinuousOn.abs).const_mul _).intervalIntegrable fun t ht => ?_
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (abs_bernoulliFun_two_mul_le hk ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          (abs_nonneg _)
    _ = 4 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k) *
          ∫ t in ((N + i : ℕ) : ℝ)..((N + i : ℕ) : ℝ) + 1, |F (2 * k) t| :=
        intervalIntegral.integral_const_mul _ _

/--
**The remainder of even order.** For a function with the derivatives `F 1`, `F 2`, … on
`[N, N + L]`, the remainder of the order `2 k ≥ 2` is at most `4 (2 k)! / (2 π) ^ (2 k)` times
the integral of `|F (2 k)|`.
-/
theorem abs_remainder_le (N L : ℕ) {k : ℕ} (hk : k ≠ 0)
    (hF : ∀ j, ∀ t ∈ Icc (N : ℝ) ((N + L : ℕ) : ℝ), HasDerivAt (F j) (F (j + 1) t) t) :
    |remainder F N L (2 * k)| ≤ 4 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k) *
      ∫ t in (N : ℝ)..((N + L : ℕ) : ℝ), |F (2 * k) t| :=
  abs_remainder_le_of_continuousOn N L hk fun t ht =>
    (hF (2 * k) t ht).continuousAt.continuousWithinAt

end FloatLib.Numerics
