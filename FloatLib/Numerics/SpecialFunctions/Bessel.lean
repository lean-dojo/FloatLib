/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.SpecialFunctions.Hypergeometric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The Bessel functions of natural order at a real argument

* `Numerics.besselJ n x` is the Bessel function of the first kind `J_n x`: the real part of
  Mathlib's `Complex.besselJ n x`.
* `Numerics.besselI n x` is the modified Bessel function of the first kind `I_n x`. Mathlib has
  none, so it is defined by its series
  ([DLMF 10.25.2](https://dlmf.nist.gov/10.25.E2)), in the form that Mathlib gives `J`:
  `(x / 2) ^ n / n ! * ₀F₁ (; n + 1; (x / 2) ^ 2)`.

`besselJ_eq_hypergeometric` puts `J_n` in the same form,
`(x / 2) ^ n / n ! * ₀F₁ (; n + 1; -(x / 2) ^ 2)`, with `Numerics.hypergeometric` for `₀F₁`. So
both are hypergeometric series at a rational argument, which is what their enclosures use.

Both functions extend to entire functions bounded by `(|w| / 2) ^ n exp (|w|² / 4) / n !`, so by
Cauchy's estimate on a unit circle they change between two real arguments by at most
`besselSlope n (max |u| |v|)` times their distance (`abs_besselJ_sub_besselJ_le`,
`abs_besselI_sub_besselI_le`), which is how an error of the argument is propagated.

* `hasSum_besselI`: `I_n x = ∑ (x / 2) ^ (2 k + n) / (k ! (n + k)!)` at every real `x`. Term by
  term against the exponential series, `|I_n x| ≤ exp |x|` (`abs_besselI_le_exp`), and `I_n`
  changes between two reals by at most `exp (max |u| |v|)` times their distance
  (`abs_besselI_sub_besselI_le_exp`).
* `Numerics.besselIe n x = exp (-|x|) I_n x` is the exponentially scaled function. It stays
  within one in magnitude (`abs_besselIe_le_one`) and changes by at most twice the distance of
  two arguments (`abs_besselIe_sub_besselIe_le`).
-/

@[expose] public section

namespace FloatLib.Numerics

open Complex

/-- The Bessel function of the first kind `J_n` of natural order at a real argument: the real
part of Mathlib's `Complex.besselJ n x`. -/
noncomputable def besselJ (n : ℕ) (x : ℝ) : ℝ :=
  (Complex.besselJ n x).re

/-- The modified Bessel function of the first kind `I_n` of natural order at a real argument:
`(x / 2) ^ n / n ! * ₀F₁ (; n + 1; (x / 2) ^ 2)` (DLMF 10.25.2). -/
noncomputable def besselI (n : ℕ) (x : ℝ) : ℝ :=
  (x / 2) ^ n / n.factorial * hypergeometric [] [(n : ℚ) + 1] ((x / 2) ^ 2)

/-- `₀F₁ (; n + 1; z)` is `n !` times Mathlib's regularized function at a real argument. -/
theorem hypergeometric_nil_singleton (n : ℕ) (z : ℝ) :
    hypergeometric [] [(n : ℚ) + 1] z =
      n.factorial * (regularizedHGFun 0 {(n : ℂ) + 1} z).re := by
  have hcoeff : regularizedHGFunCoeff (0 : Multiset ℂ) {(n : ℂ) + 1} 0 =
      ((n.factorial : ℝ) : ℂ)⁻¹ := by
    simp [regularizedHGFunCoeff, Complex.Gamma_nat_eq_factorial]
  have hupper : (([] : List ℚ).map ((↑) : ℚ → ℂ) : Multiset ℂ) = 0 := rfl
  have hlower : (([(n : ℚ) + 1].map ((↑) : ℚ → ℂ) : List ℂ) : Multiset ℂ) = {(n : ℂ) + 1} := by
    simp
  rw [hypergeometric, hupper, hlower, hcoeff, div_inv_eq_mul, mul_comm, Complex.re_ofReal_mul]

/-- **`J_n` as a hypergeometric series**:
`J_n x = (x / 2) ^ n / n ! * ₀F₁ (; n + 1; -(x / 2) ^ 2)`. -/
theorem besselJ_eq_hypergeometric (n : ℕ) (x : ℝ) :
    besselJ n x =
      (x / 2) ^ n / n.factorial * hypergeometric [] [(n : ℚ) + 1] (-(x / 2) ^ 2) := by
  have hfactorial : (n.factorial : ℝ) ≠ 0 := by positivity
  have hpower : ((x : ℂ) / 2) ^ (n : ℂ) = (((x / 2) ^ n : ℝ) : ℂ) := by
    rw [Complex.cpow_natCast]
    push_cast
    rfl
  have hargument : -((x : ℂ) / 2) ^ 2 = ((-(x / 2) ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [besselJ, Complex.besselJ, hypergeometric_nil_singleton, hpower, hargument,
    Complex.re_ofReal_mul]
  field_simp

/-! ## How fast the two functions change -/

/-- The entire function `(w / 2) ^ n ₀F̃₁ (; n + 1; σ (w / 2) ^ 2)`: `J_n` for `σ = -1` and `I_n`
for `σ = 1`. -/
private noncomputable def kernel (σ : ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  (w / 2) ^ n * regularizedHGFun 0 {(n : ℂ) + 1} (σ * (w / 2) ^ 2)

/-- The coefficients of Mathlib's regularized `₀F̃₁ (; n + 1; z)` are `1 / (k ! (n + k)!)`. -/
private theorem regularizedHGFunCoeff_zero_singleton (n k : ℕ) :
    regularizedHGFunCoeff (0 : Multiset ℂ) {(n : ℂ) + 1} k =
      1 / ((k.factorial : ℂ) * ((n + k).factorial : ℂ)) := by
  have hgamma : Complex.Gamma ((n : ℂ) + 1 + k) = ((n + k).factorial : ℂ) := by
    rw [← Complex.Gamma_nat_eq_factorial]
    push_cast
    ring_nf
  simp [regularizedHGFunCoeff, hgamma]

/-- The exponential series at a real. -/
private theorem hasSum_exp (a : ℝ) :
    HasSum (fun m : ℕ => a ^ m / (m.factorial : ℝ)) (Real.exp a) := by
  have h := NormedSpace.expSeries_div_hasSum_exp a
  rwa [← Real.exp_eq_exp_ℝ] at h

/-- Mathlib's regularized `₀F̃₁ (; n + 1; z)` is at most `exp |z| / n !` in magnitude. -/
private theorem norm_regularizedHGFun_le (n : ℕ) (z : ℂ) :
    ‖regularizedHGFun 0 {(n : ℂ) + 1} z‖ ≤ Real.exp ‖z‖ / n.factorial := by
  have hradius : (regularizedHGFunSeries 0 {(n : ℂ) + 1}).radius = ⊤ :=
    radius_regularizedHGFunSeries_zero_eq_top
  have hseries := (regularizedHGFunSeries 0 {(n : ℂ) + 1}).hasSum (x := z) (by simp [hradius])
  have hexp : HasSum (fun k : ℕ => ‖z‖ ^ k / (k.factorial : ℝ) / n.factorial)
      (Real.exp ‖z‖ / n.factorial) :=
    (hasSum_exp ‖z‖).div_const _
  refine hseries.norm_le_of_bounded hexp fun k => ?_
  have hvalue := regularizedHGFunCoeff_zero_singleton n k
  have hcoeff : ‖regularizedHGFunCoeff (0 : Multiset ℂ) {(n : ℂ) + 1} k‖ ≤
      1 / ((k.factorial : ℝ) * n.factorial) := by
    rw [hvalue, norm_div, norm_one, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.factorial_le (Nat.le_add_right n k)) (by positivity)
  rw [regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq, norm_smul, norm_pow]
  calc ‖regularizedHGFunCoeff (0 : Multiset ℂ) {(n : ℂ) + 1} k‖ * ‖z‖ ^ k
      ≤ 1 / ((k.factorial : ℝ) * n.factorial) * ‖z‖ ^ k :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = ‖z‖ ^ k / (k.factorial : ℝ) / n.factorial := by field_simp

/-- The kernel is at most `(|w| / 2) ^ n exp (|w|² / 4) / n !` in magnitude. -/
private theorem norm_kernel_le {σ : ℂ} (hσ : ‖σ‖ = 1) (n : ℕ) (w : ℂ) :
    ‖kernel σ n w‖ ≤ (‖w‖ / 2) ^ n * (Real.exp (‖w‖ ^ 2 / 4) / n.factorial) := by
  have htwo : ‖(2 : ℂ)‖ = 2 := by simp
  have hargument : ‖σ * (w / 2) ^ 2‖ = ‖w‖ ^ 2 / 4 := by
    rw [norm_mul, hσ, one_mul, norm_pow, norm_div, htwo]
    ring
  have h := norm_regularizedHGFun_le n (σ * (w / 2) ^ 2)
  rw [hargument] at h
  rw [kernel, norm_mul, norm_pow, norm_div, htwo]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The kernel is differentiable everywhere. -/
private theorem differentiable_kernel (σ : ℂ) (n : ℕ) : Differentiable ℂ (kernel σ n) := by
  intro w
  have hinner : DifferentiableAt ℂ (fun w : ℂ => σ * (w / 2) ^ 2) w := by fun_prop
  have hseries := ((analyticAt_regularizedHGFun_zero (b := {(n : ℂ) + 1})
    (σ * (w / 2) ^ 2)).differentiableAt).comp w hinner
  have hpower : DifferentiableAt ℂ (fun w : ℂ => (w / 2) ^ n) w := by fun_prop
  exact hpower.mul hseries

/--
The bound on the slope of `J_n` and of `I_n` between two reals of magnitude at most `radius`:
`((radius + 1) / 2) ^ n exp ((radius + 1) ^ 2 / 4) / n !`.
-/
noncomputable def besselSlope (n : ℕ) (radius : ℝ) : ℝ :=
  ((radius + 1) / 2) ^ n * (Real.exp ((radius + 1) ^ 2 / 4) / n.factorial)

/-- The slope bound is not negative at a radius that is not negative. -/
theorem besselSlope_nonneg (n : ℕ) {radius : ℝ} (hradius : 0 ≤ radius) :
    0 ≤ besselSlope n radius := by
  unfold besselSlope
  positivity

/-- The real part of the kernel changes between two reals by at most the slope bound times their
distance, by Cauchy's estimate of its derivative on unit circles. -/
private theorem abs_re_kernel_sub_le {σ : ℂ} (hσ : ‖σ‖ = 1) (n : ℕ) (u v : ℝ) :
    |(kernel σ n u).re - (kernel σ n v).re| ≤ besselSlope n (max |u| |v|) * |u - v| := by
  have : (0 : ℝ) ≤ max |u| |v| := (abs_nonneg u).trans (le_max_left _ _)
  have hmember : ∀ t ∈ Set.uIcc u v, |t| ≤ max |u| |v| := by
    intro t ht
    rw [Set.mem_uIcc] at ht
    have hu := le_max_left |u| |v|
    have hv := le_max_right |u| |v|
    rw [abs_le]
    rcases ht with ⟨h, h'⟩ | ⟨h, h'⟩ <;> constructor <;>
      linarith [neg_abs_le u, neg_abs_le v, le_abs_self u, le_abs_self v]
  have hderiv : ∀ t : ℝ, |t| ≤ max |u| |v| →
      ‖deriv (kernel σ n) (t : ℂ)‖ ≤ besselSlope n (max |u| |v|) := by
    intro t ht
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := (t : ℂ)) (R := 1)
      (C := besselSlope n (max |u| |v|)) one_pos (differentiable_kernel σ n).diffContOnCl
      (fun z hz => by
        have hdistance : ‖z - t‖ = 1 := by simpa [dist_eq_norm] using hz
        have hnorm : ‖z‖ ≤ max |u| |v| + 1 := by
          calc ‖z‖ = ‖(z - t) + t‖ := by rw [sub_add_cancel]
            _ ≤ ‖z - t‖ + ‖(t : ℂ)‖ := norm_add_le _ _
            _ ≤ max |u| |v| + 1 := by
                rw [hdistance, Complex.norm_real, Real.norm_eq_abs]
                linarith
        refine (norm_kernel_le hσ n z).trans ?_
        unfold besselSlope
        gcongr)
    simpa using h
  have hreal : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (kernel σ n x).re)
      (deriv (kernel σ n) (t : ℂ)).re t :=
    fun t => ((differentiable_kernel σ n (t : ℂ)).hasDerivAt).real_of_complex
  have hmean := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun x : ℝ => (kernel σ n x).re) (C := besselSlope n (max |u| |v|))
    (s := Set.uIcc u v) (fun t _ => (hreal t).differentiableAt)
    (fun t ht => by
      rw [(hreal t).deriv, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (hderiv t (hmember t ht)))
    (convex_uIcc u v) Set.right_mem_uIcc Set.left_mem_uIcc
  simpa [Real.norm_eq_abs] using hmean

/-- `J_n` at a real argument is the real part of the kernel with `σ = -1`. -/
private theorem besselJ_eq_re_kernel (n : ℕ) (x : ℝ) : besselJ n x = (kernel (-1) n x).re := by
  rw [besselJ, Complex.besselJ, kernel, Complex.cpow_natCast, neg_one_mul]

/-- `I_n` at a real argument is the real part of the kernel with `σ = 1`. -/
private theorem besselI_eq_re_kernel (n : ℕ) (x : ℝ) : besselI n x = (kernel 1 n x).re := by
  have hfactorial : (n.factorial : ℝ) ≠ 0 := by positivity
  have hpower : ((x : ℂ) / 2) ^ n = (((x / 2) ^ n : ℝ) : ℂ) := by
    push_cast
    rfl
  have hargument : (1 : ℂ) * ((x : ℂ) / 2) ^ 2 = (((x / 2) ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [besselI, hypergeometric_nil_singleton, kernel, hpower, hargument, Complex.re_ofReal_mul]
  field_simp

/--
**`J_n` changes slowly between two reals.** It changes by at most
`besselSlope n (max |u| |v|)` times their distance.
-/
theorem abs_besselJ_sub_besselJ_le (n : ℕ) (u v : ℝ) :
    |besselJ n u - besselJ n v| ≤ besselSlope n (max |u| |v|) * |u - v| := by
  rw [besselJ_eq_re_kernel, besselJ_eq_re_kernel]
  exact abs_re_kernel_sub_le (by simp) n u v

/--
**`I_n` changes slowly between two reals.** It changes by at most
`besselSlope n (max |u| |v|)` times their distance.
-/
theorem abs_besselI_sub_besselI_le (n : ℕ) (u v : ℝ) :
    |besselI n u - besselI n v| ≤ besselSlope n (max |u| |v|) * |u - v| := by
  rw [besselI_eq_re_kernel, besselI_eq_re_kernel]
  exact abs_re_kernel_sub_le (by simp) n u v

/-! ## The series of `I_n` -/

/-- **The series of `I_n`** (DLMF 10.25.2): `I_n x = ∑ (x / 2) ^ (2 k + n) / (k ! (n + k)!)` at
every real `x`. -/
theorem hasSum_besselI (n : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ => (x / 2) ^ (2 * k + n) / ((k.factorial : ℝ) * ((n + k).factorial : ℝ)))
      (besselI n x) := by
  have hradius : (regularizedHGFunSeries 0 {(n : ℂ) + 1}).radius = ⊤ :=
    radius_regularizedHGFunSeries_zero_eq_top
  have hseries := (regularizedHGFunSeries 0 {(n : ℂ) + 1}).hasSum
    (x := (((x / 2) ^ 2 : ℝ) : ℂ)) (by simp [hradius])
  have hterm : ∀ k : ℕ,
      ((regularizedHGFunSeries 0 {(n : ℂ) + 1}) k fun _ => (((x / 2) ^ 2 : ℝ) : ℂ)) =
        (((x / 2) ^ (2 * k) / ((k.factorial : ℝ) * ((n + k).factorial : ℝ)) : ℝ) : ℂ) := by
    intro k
    rw [regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
      regularizedHGFunCoeff_zero_singleton, smul_eq_mul, pow_mul]
    push_cast
    ring
  have hsum : HasSum
      (fun k : ℕ => (x / 2) ^ (2 * k) / ((k.factorial : ℝ) * ((n + k).factorial : ℝ)))
      (regularizedHGFun 0 {(n : ℂ) + 1} (((x / 2) ^ 2 : ℝ) : ℂ)).re := by
    have h := Complex.hasSum_re (hseries.congr_fun fun k => (hterm k).symm)
    simp only [Complex.ofReal_re] at h
    exact h
  have hvalue : (x / 2) ^ n * (regularizedHGFun 0 {(n : ℂ) + 1} (((x / 2) ^ 2 : ℝ) : ℂ)).re =
      besselI n x := by
    have hfactorial : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [besselI, hypergeometric_nil_singleton]
    field_simp
  have hscaled := hsum.mul_left ((x / 2) ^ n)
  rw [hvalue] at hscaled
  refine hscaled.congr_fun fun k => ?_
  rw [pow_add]
  ring

/-- `I_n 0` is one for the order zero and zero for the others. -/
theorem besselI_zero (n : ℕ) : besselI n 0 = if n = 0 then 1 else 0 := by
  have hzero : ∀ k : ℕ, k ≠ 0 →
      ((0 : ℝ) / 2) ^ (2 * k + n) / ((k.factorial : ℝ) * ((n + k).factorial : ℝ)) = 0 := by
    intro k hk
    rw [zero_div, zero_pow (by omega), zero_div]
  have hsingle := hasSum_single 0 fun k hk => hzero k hk
  rw [(hasSum_besselI n 0).unique hsingle]
  split_ifs with hn
  · subst hn
    simp
  · simp [hn]

/-- `(2 k + n)! ≤ 2 ^ (2 k + n) k ! (n + k)!`: a binomial coefficient is at most the power of
two. -/
private theorem factorial_le_two_pow_mul (n k : ℕ) :
    (2 * k + n).factorial ≤ 2 ^ (2 * k + n) * (k.factorial * (n + k).factorial) := by
  have hchoose := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k + n by omega)
  rw [show 2 * k + n - k = n + k by omega] at hchoose
  calc (2 * k + n).factorial
      = (2 * k + n).choose k * k.factorial * (n + k).factorial := hchoose.symm
    _ ≤ 2 ^ (2 * k + n) * k.factorial * (n + k).factorial :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
    _ = 2 ^ (2 * k + n) * (k.factorial * (n + k).factorial) := Nat.mul_assoc _ _ _

/-- `1 / (2 ^ (2 k + n) k ! (n + k)!) ≤ 1 / (2 k + n)!`. -/
private theorem one_div_two_pow_mul_le (n k : ℕ) :
    1 / ((2 : ℝ) ^ (2 * k + n) * ((k.factorial : ℝ) * ((n + k).factorial : ℝ))) ≤
      1 / ((2 * k + n).factorial : ℝ) :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast factorial_le_two_pow_mul n k)

/-- The sum of a part of the exponential series at `a ≥ 0`, along an injective choice of its
terms, is at most `exp a`. -/
private theorem tsum_exp_comp_le {a : ℝ} (ha : 0 ≤ a) {index : ℕ → ℕ}
    (hindex : Function.Injective index) :
    Summable (fun k : ℕ => a ^ index k / ((index k).factorial : ℝ)) ∧
      ∑' k : ℕ, a ^ index k / ((index k).factorial : ℝ) ≤ Real.exp a := by
  have hexp := hasSum_exp a
  have hpart : Summable fun k : ℕ => a ^ index k / ((index k).factorial : ℝ) :=
    hexp.summable.comp_injective hindex
  refine ⟨hpart, ?_⟩
  rw [← hexp.tsum_eq]
  exact hpart.tsum_le_tsum_of_inj index hindex (fun m _ => by positivity) (fun _ => le_rfl)
    hexp.summable

/-- `|I_n x| ≤ exp |x|` at every real `x`. -/
theorem abs_besselI_le_exp (n : ℕ) (x : ℝ) : |besselI n x| ≤ Real.exp |x| := by
  have hindex : Function.Injective fun k : ℕ => 2 * k + n := fun a b h => by
    simp only at h
    omega
  obtain ⟨hsummable, hle⟩ := tsum_exp_comp_le (abs_nonneg x) hindex
  refine ((hasSum_besselI n x).norm_le_of_bounded hsummable.hasSum fun k => ?_).trans hle
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_div, abs_two,
    abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ) * ((n + k).factorial : ℝ)), div_pow,
    div_div, div_eq_mul_one_div, div_eq_mul_one_div (|x| ^ (2 * k + n))]
  exact mul_le_mul_of_nonneg_left (one_div_two_pow_mul_le n k) (by positivity)

/-- `I_n` changes between two reals by at most `exp (max |u| |v|)` times their distance. -/
theorem abs_besselI_sub_besselI_le_exp (n : ℕ) (u v : ℝ) :
    |besselI n u - besselI n v| ≤ Real.exp (max |u| |v|) * |u - v| := by
  have hradius : (0 : ℝ) ≤ max |u| |v| := (abs_nonneg u).trans (le_max_left _ _)
  have hindex : Function.Injective fun k : ℕ => 2 * k + n - 1 := fun a b h => by
    simp only at h
    omega
  obtain ⟨hsummable, hle⟩ := tsum_exp_comp_le hradius hindex
  have hbound := ((hasSum_besselI n u).sub (hasSum_besselI n v)).norm_le_of_bounded
    (hsummable.hasSum.mul_right |u - v|) fun k => ?_
  · exact hbound.trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _))
  · have hpower := abs_pow_sub_pow_le (a := u / 2) (b := v / 2) (n := 2 * k + n)
    have hmax : max |u / 2| |v / 2| = max |u| |v| / 2 := by
      rw [abs_div, abs_div, abs_two, max_div_div_right (by norm_num)]
    have hdifference : |u / 2 - v / 2| = |u - v| / 2 := by
      rw [← sub_div, abs_div, abs_two]
    rw [hmax, hdifference] at hpower
    have hpositive : (0 : ℝ) < (k.factorial : ℝ) * ((n + k).factorial : ℝ) := by positivity
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hpositive]
    rcases Nat.eq_zero_or_pos (2 * k + n) with hzero | hpos
    · rw [hzero, pow_zero, pow_zero, sub_self, abs_zero, zero_div]
      positivity
    · have hcount : ((2 * k + n : ℕ) : ℝ) / ((2 * k + n).factorial : ℝ) =
          1 / ((2 * k + n - 1).factorial : ℝ) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hm, Nat.succ_sub_one, Nat.factorial_succ]
        push_cast
        field_simp
      have hsplit : (max |u| |v| / 2) ^ (2 * k + n - 1) =
          max |u| |v| ^ (2 * k + n - 1) * 2 / 2 ^ (2 * k + n) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hm, Nat.succ_sub_one, div_pow, pow_succ]
        field_simp
      calc |(u / 2) ^ (2 * k + n) - (v / 2) ^ (2 * k + n)| /
            ((k.factorial : ℝ) * ((n + k).factorial : ℝ))
          ≤ |u - v| / 2 * ((2 * k + n : ℕ) : ℝ) * (max |u| |v| / 2) ^ (2 * k + n - 1) /
              ((k.factorial : ℝ) * ((n + k).factorial : ℝ)) :=
            div_le_div_of_nonneg_right hpower hpositive.le
        _ = max |u| |v| ^ (2 * k + n - 1) * |u - v| * ((2 * k + n : ℕ) : ℝ) *
              (1 / ((2 : ℝ) ^ (2 * k + n) *
                ((k.factorial : ℝ) * ((n + k).factorial : ℝ)))) := by
            rw [hsplit]
            field_simp
        _ ≤ max |u| |v| ^ (2 * k + n - 1) * |u - v| * ((2 * k + n : ℕ) : ℝ) *
              (1 / ((2 * k + n).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (one_div_two_pow_mul_le n k) (by positivity)
        _ = max |u| |v| ^ (2 * k + n - 1) / ((2 * k + n - 1).factorial : ℝ) * |u - v| := by
            rw [div_eq_mul_one_div (max |u| |v| ^ (2 * k + n - 1)), ← hcount]
            ring

/-! ## The scaled function -/

/-- The exponentially scaled modified Bessel function of the first kind `exp (-|x|) I_n x`. -/
noncomputable def besselIe (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-|x|) * besselI n x

/-- `exp (-|x|) exp |x| = 1`. -/
private theorem exp_neg_abs_mul_exp_abs (x : ℝ) : Real.exp (-|x|) * Real.exp |x| = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- The scaled function at zero is one for the order zero and zero for the others. -/
theorem besselIe_zero (n : ℕ) : besselIe n 0 = if n = 0 then 1 else 0 := by
  simp [besselIe, besselI_zero]

/-- The scaled function stays within one in magnitude. -/
theorem abs_besselIe_le_one (n : ℕ) (x : ℝ) : |besselIe n x| ≤ 1 := by
  rw [besselIe, abs_mul, abs_of_pos (Real.exp_pos _), ← exp_neg_abs_mul_exp_abs x]
  exact mul_le_mul_of_nonneg_left (abs_besselI_le_exp n x) (Real.exp_pos _).le

/--
**The scaled function changes slowly.** Between two reals `exp (-|x|) I_n x` changes by at most
twice their distance.
-/
theorem abs_besselIe_sub_besselIe_le (n : ℕ) (u v : ℝ) :
    |besselIe n u - besselIe n v| ≤ 2 * |u - v| := by
  wlog huv : |v| ≤ |u| generalizing u v
  · have h := this v u (le_of_not_ge huv)
    rwa [abs_sub_comm, abs_sub_comm v u] at h
  have hslope := abs_besselI_sub_besselI_le_exp n u v
  rw [max_eq_left huv] at hslope
  have hsplit : besselIe n u - besselIe n v =
      Real.exp (-|u|) * (besselI n u - besselI n v) +
        besselI n v * (Real.exp (-|u|) - Real.exp (-|v|)) := by
    rw [besselIe, besselIe]
    ring
  have hfirst : |Real.exp (-|u|) * (besselI n u - besselI n v)| ≤ |u - v| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-|u|) * |besselI n u - besselI n v|
        ≤ Real.exp (-|u|) * (Real.exp |u| * |u - v|) :=
          mul_le_mul_of_nonneg_left hslope (Real.exp_pos _).le
      _ = |u - v| := by rw [← mul_assoc, exp_neg_abs_mul_exp_abs, one_mul]
  have hsecond : |besselI n v * (Real.exp (-|u|) - Real.exp (-|v|))| ≤ |u - v| := by
    have : 0 ≤ |u| - |v| := sub_nonneg.mpr huv
    have hpositive := Real.exp_pos (-|v|)
    have hfactor : Real.exp (-|u|) = Real.exp (-|v|) * Real.exp (-(|u| - |v|)) := by
      rw [← Real.exp_add]
      ring_nf
    have hlower : 1 - (|u| - |v|) ≤ Real.exp (-(|u| - |v|)) := by
      linarith [Real.add_one_le_exp (-(|u| - |v|))]
    have hupper : Real.exp (-(|u| - |v|)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hvalue : |Real.exp (-|u|) - Real.exp (-|v|)| ≤ Real.exp (-|v|) * (|u| - |v|) := by
      rw [hfactor, abs_sub_comm, abs_of_nonneg (by nlinarith)]
      nlinarith
    rw [abs_mul]
    calc |besselI n v| * |Real.exp (-|u|) - Real.exp (-|v|)|
        ≤ Real.exp |v| * (Real.exp (-|v|) * (|u| - |v|)) :=
          mul_le_mul (abs_besselI_le_exp n v) hvalue (abs_nonneg _) (Real.exp_pos _).le
      _ = |u| - |v| := by
          rw [← mul_assoc, mul_comm (Real.exp |v|), exp_neg_abs_mul_exp_abs, one_mul]
      _ ≤ |u - v| := abs_sub_abs_le_abs_sub u v
  rw [hsplit]
  linarith [abs_add_le (Real.exp (-|u|) * (besselI n u - besselI n v))
    (besselI n v * (Real.exp (-|u|) - Real.exp (-|v|)))]

end FloatLib.Numerics
