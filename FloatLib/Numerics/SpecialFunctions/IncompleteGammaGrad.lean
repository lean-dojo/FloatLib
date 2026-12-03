/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.SpecialFunctions.Digamma
public import FloatLib.Numerics.SpecialFunctions.IncompleteGamma
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The derivative of the incomplete gamma function in its first argument

`Numerics.igammaGradA a x` is `∂P (a, x) / ∂a`, the derivative of the regularized lower
incomplete gamma function in its first argument: Mathlib's `deriv` of `fun s => igamma s x`.
The name is that of the array libraries.

## Main statements

* `hasDerivAt_igamma`: for `0 < a` and `0 < x`, `fun s => igamma s x` has the derivative
  `P (a, x) (log x - ψ a) - x ^ a / Γ a * ∑ (-x) ^ k / (k ! (a + k)²)` at `a`, with the digamma
  function `ψ`. The series of `∫₀ˣ t ^ (a - 1) exp (-t) dt` is differentiated term by term.
* `igammaGradA_zero`: the derivative is zero at `x = 0`.
* `igammaGradA_eq_exp_mul`: for rational `a > 0` and `x > 0`,
  `∂P / ∂a = P (a, x) (log x - ψ a) - exp (a log x - lgamma a) / a² * ₂F₂ (a, a; a + 1, a + 1; -x)`,
  the form that is evaluated: the last factor is a hypergeometric series.
-/

@[expose] public section

open Real Filter Set
open scoped Topology

noncomputable section

namespace FloatLib.Numerics

/-- The derivative of the regularized lower incomplete gamma function in its first argument,
`∂P (a, x) / ∂a`: Mathlib's `deriv` of `fun s => igamma s x`. -/
def igammaGradA (a x : ℝ) : ℝ :=
  deriv (fun s : ℝ => igamma s x) a

/-- At `x = 0` the derivative in the first argument is zero: `P (a, 0) = 0` for every `a`. -/
@[simp] theorem igammaGradA_zero (a : ℝ) : igammaGradA a 0 = 0 := by
  simp [igammaGradA]

/-- The series `∑ (-x) ^ k / (k ! (s + k))` has the derivative `-∑ (-x) ^ k / (k ! (a + k)²)` in
`s` at `a > 0`. -/
private theorem hasDerivAt_tsum_term {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (fun s : ℝ => ∑' k : ℕ, (-x) ^ k / ((k.factorial : ℝ) * (s + k)))
      (∑' k : ℕ, -((-x) ^ k / ((k.factorial : ℝ) * (a + k) ^ 2))) a := by
  have hterm : ∀ (k : ℕ) (s : ℝ), s ∈ Ioi (a / 2) →
      HasDerivAt (fun s : ℝ => (-x) ^ k / ((k.factorial : ℝ) * (s + k)))
        (-((-x) ^ k / ((k.factorial : ℝ) * (s + k) ^ 2))) s := by
    intro k s hs
    have hpositive : (0 : ℝ) < s + k :=
      add_pos_of_pos_of_nonneg ((half_pos ha).trans hs) (Nat.cast_nonneg k)
    have hfactorial : (k.factorial : ℝ) ≠ 0 := by positivity
    have hdenominator : HasDerivAt (fun s : ℝ => (k.factorial : ℝ) * (s + k)) (k.factorial : ℝ)
        s := by
      simpa using ((hasDerivAt_id s).add_const (k : ℝ)).const_mul (k.factorial : ℝ)
    have h := (hasDerivAt_const s ((-x) ^ k)).div hdenominator
      (mul_ne_zero hfactorial hpositive.ne')
    convert h using 1
    field_simp
    ring
  have hbound : ∀ (k : ℕ) (s : ℝ), s ∈ Ioi (a / 2) →
      ‖-((-x) ^ k / ((k.factorial : ℝ) * (s + k) ^ 2))‖ ≤
        4 / a ^ 2 * (|x| ^ k / (k.factorial : ℝ)) := by
    intro k s hs
    have hlower : a / 2 ≤ s + k :=
      (le_of_lt hs).trans (le_add_of_nonneg_right (Nat.cast_nonneg k))
    have hsquare : a ^ 2 / 4 ≤ (s + k) ^ 2 := by nlinarith
    have hfactorial : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have hpositive : (0 : ℝ) < (k.factorial : ℝ) * (s + k) ^ 2 :=
      mul_pos hfactorial (lt_of_lt_of_le (by positivity) hsquare)
    rw [norm_neg, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_pos hpositive]
    calc |x| ^ k / ((k.factorial : ℝ) * (s + k) ^ 2)
        ≤ |x| ^ k / ((k.factorial : ℝ) * (a ^ 2 / 4)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hsquare hfactorial.le)
      _ = 4 / a ^ 2 * (|x| ^ k / (k.factorial : ℝ)) := by field_simp
  have hpoint : Summable fun k : ℕ => (-x) ^ k / ((k.factorial : ℝ) * (a + k)) := by
    refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial |x|).mul_left (1 / a))
      fun k => ?_
    have hfactorial : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have hshift : a ≤ a + k := le_add_of_nonneg_right (Nat.cast_nonneg k)
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
      abs_of_pos (mul_pos hfactorial (lt_of_lt_of_le ha hshift))]
    calc |x| ^ k / ((k.factorial : ℝ) * (a + k))
        ≤ |x| ^ k / ((k.factorial : ℝ) * a) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hshift hfactorial.le)
      _ = 1 / a * (|x| ^ k / (k.factorial : ℝ)) := by field_simp
  exact hasDerivAt_tsum_of_isPreconnected
    ((Real.summable_pow_div_factorial |x|).mul_left (4 / a ^ 2)) isOpen_Ioi
    (convex_Ioi (a / 2)).isPreconnected hterm hbound (mem_Ioi.mpr (half_lt_self ha)) hpoint
    (mem_Ioi.mpr (half_lt_self ha))

/-- The gamma function has the derivative `Γ a ψ a` at `a > 0`. -/
private theorem hasDerivAt_Gamma {a : ℝ} (ha : 0 < a) :
    HasDerivAt Real.Gamma (Real.Gamma a * digamma a) a := by
  have hdifferentiable : DifferentiableAt ℝ Real.Gamma a :=
    Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hgamma : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hlog := digamma_eq_deriv_log_gamma ha
  rw [deriv.log hdifferentiable hgamma] at hlog
  have hvalue : Real.Gamma a * digamma a = deriv Real.Gamma a := by
    rw [hlog]
    field_simp
  rw [hvalue]
  exact hdifferentiable.hasDerivAt

/--
**The derivative of `P (a, x)` in `a`.** For `0 < a` and `0 < x`, `fun s => igamma s x` has the
derivative `P (a, x) (log x - ψ a) - x ^ a / Γ a * ∑ (-x) ^ k / (k ! (a + k)²)` at `a`.
-/
theorem hasDerivAt_igamma {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (fun s : ℝ => igamma s x)
      (igamma a x * (Real.log x - digamma a) -
        x ^ a / Real.Gamma a * ∑' k : ℕ, (-x) ^ k / ((k.factorial : ℝ) * (a + k) ^ 2)) a := by
  have hgamma := Real.Gamma_pos_of_pos ha
  have hform : ∀ s : ℝ, 0 < s → igamma s x =
      x ^ s * (∑' k : ℕ, (-x) ^ k / ((k.factorial : ℝ) * (s + k))) / Real.Gamma s := by
    intro s hs
    rw [igamma, ← (hasSum_integral_rpow_mul_exp_neg hs hx.le).tsum_eq, tsum_mul_left]
  have hpower : HasDerivAt (fun s : ℝ => x ^ s) (x ^ a * Real.log x) a :=
    (Real.hasStrictDerivAt_const_rpow hx a).hasDerivAt
  have hproduct : HasDerivAt
      (fun s : ℝ => x ^ s * ∑' k : ℕ, (-x) ^ k / ((k.factorial : ℝ) * (s + k)))
      (x ^ a * Real.log x * (∑' k : ℕ, (-x) ^ k / ((k.factorial : ℝ) * (a + k))) +
        x ^ a * ∑' k : ℕ, -((-x) ^ k / ((k.factorial : ℝ) * (a + k) ^ 2))) a :=
    hpower.mul (hasDerivAt_tsum_term ha x)
  have hquotient : HasDerivAt
      (fun s : ℝ =>
        x ^ s * (∑' k : ℕ, (-x) ^ k / ((k.factorial : ℝ) * (s + k))) / Real.Gamma s)
      (((x ^ a * Real.log x * (∑' k : ℕ, (-x) ^ k / ((k.factorial : ℝ) * (a + k))) +
          x ^ a * ∑' k : ℕ, -((-x) ^ k / ((k.factorial : ℝ) * (a + k) ^ 2))) * Real.Gamma a -
        x ^ a * (∑' k : ℕ, (-x) ^ k / ((k.factorial : ℝ) * (a + k))) *
          (Real.Gamma a * digamma a)) / Real.Gamma a ^ 2) a :=
    hproduct.div (hasDerivAt_Gamma ha) hgamma.ne'
  have hlocal : (fun s : ℝ => igamma s x) =ᶠ[𝓝 a] fun s : ℝ =>
      x ^ s * (∑' k : ℕ, (-x) ^ k / ((k.factorial : ℝ) * (s + k))) / Real.Gamma s :=
    Filter.eventually_of_mem (Ioi_mem_nhds ha) fun s hs => hform s hs
  refine (hquotient.congr_of_eventuallyEq hlocal).congr_deriv ?_
  rw [hform a ha, tsum_neg]
  generalize (∑' k : ℕ, (-x) ^ k / ((k.factorial : ℝ) * (a + k))) = series
  generalize (∑' k : ℕ, (-x) ^ k / ((k.factorial : ℝ) * (a + k) ^ 2)) = derivative
  field_simp
  ring

/-- For `0 < a` and `0 < x`,
`∂P / ∂a = P (a, x) (log x - ψ a) - x ^ a / Γ a * ∑ (-x) ^ k / (k ! (a + k)²)`. -/
theorem igammaGradA_eq {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    igammaGradA a x = igamma a x * (Real.log x - digamma a) -
      x ^ a / Real.Gamma a * ∑' k : ℕ, (-x) ^ k / ((k.factorial : ℝ) * (a + k) ^ 2) :=
  (hasDerivAt_igamma ha hx).deriv

/--
**The derivative in the form that is evaluated.** For rational `a > 0` and `x > 0`,
`∂P / ∂a = P (a, x) (log x - ψ a) - exp (a log x - lgamma a) / a² * ₂F₂ (a, a; a + 1, a + 1; -x)`.
-/
theorem igammaGradA_eq_exp_mul {a x : ℚ} (ha : 0 < a) (hx : 0 < x) :
    igammaGradA (a : ℝ) (x : ℝ) =
      igamma (a : ℝ) (x : ℝ) * (Real.log (x : ℝ) - digamma (a : ℝ)) -
        exp ((a : ℝ) * Real.log (x : ℝ) - lgamma (a : ℝ)) / (a : ℝ) ^ 2 *
          hypergeometric [a, a] [a + 1, a + 1] ((-x : ℚ) : ℝ) := by
  have hreal : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hxreal : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hgamma := Real.Gamma_pos_of_pos hreal
  have hlower : ∀ q ∈ [a + 1, a + 1], ∀ m : ℕ, q ≠ -(m : ℚ) := by
    intro q hq m h
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hq
    subst hq
    linarith [Nat.cast_nonneg (α := ℚ) m]
  have hseries := (hasSum_hypergeometric (a := [a, a]) (b := [a + 1, a + 1]) (by simp) hlower
    (-x)).div_const ((a : ℝ) ^ 2)
  have hvalue : ∑' k : ℕ, (-(x : ℝ)) ^ k / ((k.factorial : ℝ) * ((a : ℝ) + k) ^ 2) =
      hypergeometric [a, a] [a + 1, a + 1] ((-x : ℚ) : ℝ) / (a : ℝ) ^ 2 := by
    refine (hseries.congr_fun fun k => ?_).tsum_eq
    have : (0 : ℝ) < (a : ℝ) + (k : ℝ) := by positivity
    have : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have hproduct : ∏ j ∈ Finset.range k, hypergeometricRatio [a, a] [a + 1, a + 1] (-x) j =
        (-x) ^ k * a ^ 2 / ((k.factorial : ℚ) * (a + (k : ℚ)) ^ 2) :=
      prod_hypergeometricRatio_replicate ha 2 (-x) k
    rw [hproduct]
    push_cast
    field_simp
  have hpower : exp ((a : ℝ) * Real.log (x : ℝ) - lgamma (a : ℝ)) =
      (x : ℝ) ^ (a : ℝ) / Real.Gamma (a : ℝ) := by
    rw [Real.exp_sub, lgamma, Real.exp_log hgamma, Real.rpow_def_of_pos hxreal, mul_comm]
  rw [igammaGradA_eq hreal hxreal, hvalue, hpower]
  ring

end FloatLib.Numerics
