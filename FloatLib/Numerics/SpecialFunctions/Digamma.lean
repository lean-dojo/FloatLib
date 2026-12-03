/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.SpecialFunctions.HurwitzZeta
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# The digamma function at a real argument

`Numerics.digamma x` is the real part of Mathlib's `Complex.digamma x`, the logarithmic
derivative of the gamma function. This module proves what a rigorous evaluation needs.

## Main statements

* `digamma_add_natCast`: the recurrence `ψ (x + n) = ψ x + ∑ k < n, 1 / (x + k)` away from the
  poles, which carries an argument to a large one.
* `digamma_eq_deriv_log_gamma`, `digamma_le_digamma`: for `0 < x`, `ψ x` is the derivative of
  `log Γ`, so it increases, since `log Γ` is convex.
* `tendsto_log_sub_harmonic_digamma`: `ψ c` is the limit of
  `log (L + c) - ∑ i < L, 1 / (i + c)` for `0 < c`.
* `abs_digamma_sub_le`: so, by the Euler–Maclaurin formula, `ψ c` is within
  `4 (2 k - 1)! / (2 π) ^ (2 k) / c ^ (2 k)` of
  `log c - 1 / (2 c) - ∑ j < 2 k - 1, B_{j+2} / (j + 2) / c ^ (j + 2)`
  ([DLMF 5.11.2](https://dlmf.nist.gov/5.11.E2)).
* `abs_digamma_sub_digamma_le`: between two positive arguments `ψ` changes by at most
  `1 / m ^ 2 + 1 / m` times their distance, for the smaller argument `m`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace FloatLib.Numerics

/-- The digamma function at a real argument: the real part of Mathlib's `Complex.digamma`, the
logarithmic derivative of the gamma function. -/
noncomputable def digamma (x : ℝ) : ℝ :=
  (Complex.digamma x).re

/-- A real that is not the negative of a natural number is not one as a complex number. -/
private theorem ofReal_ne_neg_natCast {x : ℝ} (hx : ∀ m : ℕ, x ≠ -(m : ℝ)) (m : ℕ) :
    (x : ℂ) ≠ -(m : ℂ) := fun h => hx m (by exact_mod_cast h)

/-- **The recurrence of the digamma function**: `ψ (x + n) = ψ x + ∑ k < n, 1 / (x + k)`, at a
real `x` that is not zero or a negative integer. -/
theorem digamma_add_natCast {x : ℝ} (hx : ∀ m : ℕ, x ≠ -(m : ℝ)) (n : ℕ) :
    digamma (x + n) = digamma x + ∑ k ∈ Finset.range n, 1 / (x + (k : ℝ)) := by
  have h := Complex.digamma_apply_add_nat (ofReal_ne_neg_natCast hx) n
  have hterm : ∀ k : ℕ, ((x : ℂ) + (k : ℂ))⁻¹ = ((1 / (x + (k : ℝ)) : ℝ) : ℂ) := fun k => by
    push_cast
    ring
  rw [digamma, digamma, Complex.ofReal_add, Complex.ofReal_natCast, h, Complex.add_re,
    Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hterm, Complex.ofReal_re]

/-- For `0 < x`, `ψ x` is the derivative of `log Γ` at `x`. -/
theorem digamma_eq_deriv_log_gamma {x : ℝ} (hx : 0 < x) :
    digamma x = deriv (fun t : ℝ => Real.log (Real.Gamma t)) x := by
  have hpole : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m h => by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hcomplex := (Complex.differentiableAt_Gamma (x : ℂ)
    (ofReal_ne_neg_natCast hpole)).hasDerivAt
  have hreal : HasDerivAt Real.Gamma (deriv Complex.Gamma (x : ℂ)).re x :=
    hcomplex.real_of_complex
  have hgamma : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  rw [deriv.log hreal.differentiableAt hgamma, hreal.deriv, digamma, Complex.digamma_def,
    logDeriv_apply, Complex.Gamma_ofReal, Complex.div_ofReal_re]

/-- The digamma function increases on the positive reals. -/
theorem digamma_le_digamma {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : digamma x ≤ digamma y := by
  have hy : 0 < y := hx.trans_le hxy
  have hdifferentiable : ∀ t ∈ Set.Ioi (0 : ℝ),
      DifferentiableAt ℝ (Real.log ∘ Real.Gamma) t := by
    intro t ht
    have hpole : ∀ m : ℕ, t ≠ -(m : ℝ) := fun m h => by
      have ht0 : 0 < t := ht
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (Real.differentiableAt_log (Real.Gamma_pos_of_pos ht).ne').comp t
      (Real.differentiableAt_Gamma hpole)
  have hmonotone := Real.convexOn_log_Gamma.monotoneOn_deriv hdifferentiable
  rw [digamma_eq_deriv_log_gamma hx, digamma_eq_deriv_log_gamma hy]
  exact hmonotone hx hy hxy

/-- At a positive integer the digamma function is a harmonic number less Euler's constant. -/
theorem digamma_natCast_add_one (n : ℕ) :
    digamma ((n : ℝ) + 1) = (harmonic n : ℝ) - Real.eulerMascheroniConstant := by
  have h := Complex.digamma_nat_add_one n
  rw [digamma, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, h,
    Complex.sub_re, Complex.ofReal_re]
  congr 1

/-- `ψ (c + L) - log (c + L)` tends to zero as the natural `L` grows, for `0 < c`. -/
theorem tendsto_digamma_sub_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℕ => digamma (c + (L : ℝ)) - Real.log (c + (L : ℝ))) atTop (𝓝 0) := by
  have hfloor : (⌊c⌋₊ : ℝ) ≤ c := Nat.floor_le hc.le
  have hceil : c < (⌊c⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one c
  have hindex : Tendsto (fun L : ℕ => ⌊c⌋₊ + L) atTop atTop :=
    tendsto_atTop_mono (fun L => Nat.le_add_left L ⌊c⌋₊) tendsto_id
  have hharmonic := Real.tendsto_harmonic_sub_log_add_one.comp hindex
  have hharmonicNext := Real.tendsto_harmonic_sub_log_add_one.comp
    (hindex.comp (tendsto_add_atTop_nat 1))
  have hgap : Tendsto (fun L : ℕ => Real.log (((⌊c⌋₊ + L : ℕ) : ℝ) + 1 + 1) -
      Real.log (((⌊c⌋₊ + L : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun L : ℕ => ((⌊c⌋₊ + L : ℕ) : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hindex)
    exact (Real.tendsto_log_comp_add_sub_log 1).comp hshift
  have hlower : Tendsto (fun L : ℕ =>
      ((harmonic (⌊c⌋₊ + L) : ℝ) - Real.log (((⌊c⌋₊ + L : ℕ) : ℝ) + 1)) -
        Real.eulerMascheroniConstant -
        (Real.log (((⌊c⌋₊ + L : ℕ) : ℝ) + 1 + 1) - Real.log (((⌊c⌋₊ + L : ℕ) : ℝ) + 1)))
      atTop (𝓝 0) := by
    have h := (hharmonic.sub_const Real.eulerMascheroniConstant).sub hgap
    simpa using h
  have hupper : Tendsto (fun L : ℕ =>
      ((harmonic (⌊c⌋₊ + (L + 1)) : ℝ) - Real.log (((⌊c⌋₊ + (L + 1) : ℕ) : ℝ) + 1)) -
        Real.eulerMascheroniConstant +
        (Real.log (((⌊c⌋₊ + L : ℕ) : ℝ) + 1 + 1) - Real.log (((⌊c⌋₊ + L : ℕ) : ℝ) + 1)))
      atTop (𝓝 0) := by
    have h := (hharmonicNext.sub_const Real.eulerMascheroniConstant).add hgap
    simpa using h
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper (fun L => ?_) (fun L => ?_)
  · have hbelow : ((⌊c⌋₊ + L : ℕ) : ℝ) + 1 ≤ c + ((L + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have habove : c + ((L + 1 : ℕ) : ℝ) ≤ ((⌊c⌋₊ + L : ℕ) : ℝ) + 1 + 1 := by
      push_cast
      linarith
    have hpositive : (0 : ℝ) < ((⌊c⌋₊ + L : ℕ) : ℝ) + 1 := by positivity
    have hvalue := digamma_le_digamma hpositive hbelow
    rw [digamma_natCast_add_one] at hvalue
    have hlog := Real.log_le_log (hpositive.trans_le hbelow) habove
    linarith
  · have hbelow : ((⌊c⌋₊ + L : ℕ) : ℝ) + 1 ≤ c + ((L + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have habove : c + ((L + 1 : ℕ) : ℝ) ≤ ((⌊c⌋₊ + (L + 1) : ℕ) : ℝ) + 1 := by
      push_cast
      linarith
    have hpositive : (0 : ℝ) < ((⌊c⌋₊ + L : ℕ) : ℝ) + 1 := by positivity
    have hvalue := digamma_le_digamma (hpositive.trans_le hbelow) habove
    rw [digamma_natCast_add_one] at hvalue
    have hlog := Real.log_le_log hpositive hbelow
    have hcast : ((⌊c⌋₊ + (L + 1) : ℕ) : ℝ) + 1 = ((⌊c⌋₊ + L : ℕ) : ℝ) + 1 + 1 := by
      push_cast
      ring
    rw [hcast]
    linarith

/-- **The digamma function as a limit.** For `0 < c`, `ψ c` is the limit of
`log (L + c) - ∑ i < L, 1 / (i + c)` as `L` grows. -/
theorem tendsto_log_sub_harmonic_digamma {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℕ => Real.log ((L : ℝ) + c) -
      ∑ i ∈ Finset.range L, 1 / ((i : ℝ) + c)) atTop (𝓝 (digamma c)) := by
  have hpole : ∀ m : ℕ, c ≠ -(m : ℝ) := fun m h => by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h := (tendsto_digamma_sub_log hc).const_sub (digamma c)
  rw [sub_zero] at h
  refine h.congr fun L => ?_
  rw [digamma_add_natCast hpole L, add_comm c (L : ℝ)]
  have hsum : ∑ k ∈ Finset.range L, 1 / (c + (k : ℝ)) =
      ∑ i ∈ Finset.range L, 1 / ((i : ℝ) + c) :=
    Finset.sum_congr rfl fun i _ => by rw [add_comm]
  rw [hsum]
  ring

/--
**The digamma function at a large argument.** For `0 < c` and `k ≥ 1`, `ψ c` is within
`4 (2 k - 1)! / (2 π) ^ (2 k) / c ^ (2 k)` of `log c - 1 / (2 c)` minus the Bernoulli corrections
`B_{j+2} / (j + 2) / c ^ (j + 2)` of the orders up to `2 k`.
-/
theorem abs_digamma_sub_le {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : k ≠ 0) :
    |digamma c - (Real.log c - 1 / (2 * c) -
        ∑ j ∈ Finset.range (2 * k - 1), (bernoulli (j + 2) : ℝ) / ((j : ℝ) + 2) /
          c ^ (j + 2))| ≤
      4 * ((2 * k - 1).factorial : ℝ) / (2 * Real.pi) ^ (2 * k) / c ^ (2 * k) :=
  abs_tendsto_log_sub_harmonic_sub_le hc hk (tendsto_log_sub_harmonic_digamma hc)

/-- The sums of `1 / (i + u) ^ 2` are at most `1 / u ^ 2 + 1 / u`, for `0 < u`. -/
private theorem sum_inv_sq_le {u : ℝ} (hu : 0 < u) (L : ℕ) :
    ∑ i ∈ Finset.range L, 1 / ((i : ℝ) + u) ^ 2 ≤ 1 / u ^ 2 + 1 / u := by
  have hstrong : ∀ L : ℕ, ∑ i ∈ Finset.range (L + 1), 1 / ((i : ℝ) + u) ^ 2 ≤
      1 / u ^ 2 + 1 / u - 1 / ((L : ℝ) + u) := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ]
      have hpos : (0 : ℝ) < (L : ℝ) + u := by positivity
      have hnext : (0 : ℝ) < (L : ℝ) + 1 + u := by positivity
      have hstep : 1 / (((L + 1 : ℕ) : ℝ) + u) ^ 2 ≤
          1 / ((L : ℝ) + u) - 1 / (((L + 1 : ℕ) : ℝ) + u) := by
        push_cast
        rw [div_sub_div _ _ hpos.ne' hnext.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  rcases L with _ | L
  · simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  · have h := hstrong L
    have hpos : (0 : ℝ) < 1 / ((L : ℝ) + u) := by positivity
    linarith

/--
**The digamma function changes slowly on the positive reals.** Between two positive arguments
it changes by at most `1 / m ^ 2 + 1 / m` times their distance, for the smaller argument `m`.
-/
theorem abs_digamma_sub_digamma_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |digamma u - digamma v| ≤ (1 / min u v ^ 2 + 1 / min u v) * |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · have h := this hv hu (le_of_not_ge huv)
    rwa [abs_sub_comm, min_comm, abs_sub_comm v u] at h
  have hmonotone := digamma_le_digamma hu huv
  rw [min_eq_left huv, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmonotone),
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
  have hfinite : ∀ L : ℕ,
      (Real.log ((L : ℝ) + v) - ∑ i ∈ Finset.range L, 1 / ((i : ℝ) + v)) -
        (Real.log ((L : ℝ) + u) - ∑ i ∈ Finset.range L, 1 / ((i : ℝ) + u)) -
        (v - u) / ((L : ℝ) + u) ≤ (1 / u ^ 2 + 1 / u) * (v - u) := by
    intro L
    have hLu : (0 : ℝ) < (L : ℝ) + u := by positivity
    have hLv : (0 : ℝ) < (L : ℝ) + v := by positivity
    have hlog : Real.log ((L : ℝ) + v) - Real.log ((L : ℝ) + u) ≤ (v - u) / ((L : ℝ) + u) := by
      rw [← Real.log_div hLv.ne' hLu.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hLv hLu)).trans_eq ?_
      field_simp
      ring
    have hterms : ∑ i ∈ Finset.range L, 1 / ((i : ℝ) + u) -
        ∑ i ∈ Finset.range L, 1 / ((i : ℝ) + v) ≤
        (v - u) * ∑ i ∈ Finset.range L, 1 / ((i : ℝ) + u) ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hiu : (0 : ℝ) < (i : ℝ) + u := by positivity
      have hiv : (0 : ℝ) < (i : ℝ) + v := by positivity
      rw [div_sub_div _ _ hiu.ne' hiv.ne', one_mul, mul_one, mul_one_div,
        div_le_div_iff₀ (mul_pos hiu hiv) (by positivity)]
      have hdifference : (0 : ℝ) ≤ v - u := sub_nonneg.mpr huv
      nlinarith [mul_nonneg hdifference hiu.le, mul_nonneg (mul_nonneg hdifference hiu.le) hiu.le]
    have hsquares := mul_le_mul_of_nonneg_left (sum_inv_sq_le hu L) (sub_nonneg.mpr huv)
    linarith
  have hgap : Tendsto (fun L : ℕ => (v - u) / ((L : ℝ) + u)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hlimit := ((tendsto_log_sub_harmonic_digamma hv).sub
    (tendsto_log_sub_harmonic_digamma hu)).sub hgap
  rw [sub_zero] at hlimit
  exact le_of_tendsto' hlimit hfinite

end FloatLib.Numerics
