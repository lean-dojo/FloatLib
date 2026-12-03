/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Kernel.QProof
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# The generalized hypergeometric function at rational parameters

`Numerics.hypergeometric a b z` is the generalized hypergeometric function
`pFq (a₁, …, aₚ; b₁, …, b_q; z) = ∑ (a₁)ₖ ⋯ (aₚ)ₖ / ((b₁)ₖ ⋯ (b_q)ₖ) zᵏ / k !`
([DLMF 16.2.1](https://dlmf.nist.gov/16.2.E1)) at
rational parameters and a real argument. It is defined from Mathlib's regularized function
`Complex.regularizedHGFun`, which is the same series divided by `Γ b₁ ⋯ Γ b_q`: the quotient by
its coefficient at zero, at a real argument, and the real part.

* `hypergeometricRatio a b z k` is the ratio `z ∏ (aᵢ + k) / ((k + 1) ∏ (bⱼ + k))` of the terms
  `k + 1` and `k` of the series, a rational number at a rational `z`.
* `hasSum_hypergeometric`: for `p ≤ q` and lower parameters that are not zero or negative
  integers, the series with these ratios and first term one sums to `hypergeometric a b z`, at
  every rational `z`.

The series is what `Enclosure.RatioSeries` encloses, so every function that is such a series at
a rational argument is known by convergent enclosures.
-/

@[expose] public section

namespace FloatLib.Numerics

open Complex

/-- The product of `q + k` over the parameters `q` of a list, with the kernel's rational
arithmetic (`shiftedProduct_def`). -/
def shiftedProduct (parameters : List ℚ) (k : Nat) : ℚ :=
  parameters.foldr (fun q product => Kernel.Q.mul (Kernel.Q.add q (k : ℚ)) product) 1

/-- The shifted product, in ordinary notation. -/
theorem shiftedProduct_def (parameters : List ℚ) (k : Nat) :
    shiftedProduct parameters k = (parameters.map (· + (k : ℚ))).prod := by
  induction parameters with
  | nil => rfl
  | cons q rest ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    simp only [shiftedProduct, List.foldr_cons, Kernel.Q.mul_eq, Kernel.Q.add_eq]

/--
The ratio of the terms `k + 1` and `k` of the hypergeometric series with the upper parameters
`a`, the lower parameters `b` and the argument `z`:
`z ∏ (aᵢ + k) / ((k + 1) ∏ (bⱼ + k))` (`hypergeometricRatio_def`).
-/
def hypergeometricRatio (a b : List ℚ) (z : ℚ) (k : Nat) : ℚ :=
  Kernel.Q.div (Kernel.Q.mul z (shiftedProduct a k))
    (Kernel.Q.mul (((k + 1 : Nat) : ℚ)) (shiftedProduct b k))

/-- The ratio of consecutive terms, in ordinary notation. -/
theorem hypergeometricRatio_def (a b : List ℚ) (z : ℚ) (k : Nat) :
    hypergeometricRatio a b z k =
      z * (a.map (· + (k : ℚ))).prod / (((k : ℚ) + 1) * (b.map (· + (k : ℚ))).prod) := by
  rw [hypergeometricRatio, Kernel.Q.div_eq, Kernel.Q.mul_eq, Kernel.Q.mul_eq, shiftedProduct_def,
    shiftedProduct_def]
  push_cast
  rfl

/-- The ratio is linear in the argument. -/
theorem hypergeometricRatio_eq_mul (a b : List ℚ) (z : ℚ) (k : Nat) :
    hypergeometricRatio a b z k = z * hypergeometricRatio a b 1 k := by
  rw [hypergeometricRatio_def, hypergeometricRatio_def]
  ring

/--
The generalized hypergeometric function `pFq (a; b; z)` at rational parameters and a real
argument: Mathlib's regularized function `Complex.regularizedHGFun` over its coefficient at zero,
which is `1 / (Γ b₁ ⋯ Γ b_q)`.
-/
noncomputable def hypergeometric (a b : List ℚ) (z : ℝ) : ℝ :=
  (regularizedHGFun (a.map ((↑) : ℚ → ℂ) : List ℂ) (b.map ((↑) : ℚ → ℂ) : List ℂ) z /
    regularizedHGFunCoeff (a.map ((↑) : ℚ → ℂ) : List ℂ) (b.map ((↑) : ℚ → ℂ) : List ℂ) 0).re

/-- The product of the shifted parameters, as complex numbers. -/
private theorem cast_shifted_prod (parameters : List ℚ) (k : ℕ) :
    (((parameters.map (· + (k : ℚ))).prod : ℚ) : ℂ) =
      (((parameters.map ((↑) : ℚ → ℂ) : List ℂ) : Multiset ℂ).map (· + (k : ℂ))).prod := by
  induction parameters with
  | nil => simp
  | cons q rest ih =>
    simp only [List.map_cons, List.prod_cons, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, ih,
      ← Multiset.cons_coe, Multiset.map_cons, Multiset.prod_cons]

/-- A lower parameter that is not zero or a negative integer, as a complex number, is not the
negative of a natural number. -/
private theorem cast_ne_neg_natCast {b : List ℚ} (hb : ∀ q ∈ b, ∀ n : ℕ, q ≠ -(n : ℚ)) (n : ℕ) :
    ∀ j ∈ ((b.map ((↑) : ℚ → ℂ) : List ℂ) : Multiset ℂ), j ≠ -(n : ℂ) := by
  intro j hj
  rw [Multiset.mem_coe, List.mem_map] at hj
  obtain ⟨q, hq, rfl⟩ := hj
  intro h
  exact hb q hq n (by exact_mod_cast h)

/-- The coefficients of Mathlib's regularized series are its coefficient at zero times the
products of the ratios at the argument one. -/
private theorem regularizedHGFunCoeff_eq_mul_prod (a : List ℚ) {b : List ℚ}
    (hb : ∀ q ∈ b, ∀ n : ℕ, q ≠ -(n : ℚ)) (k : ℕ) :
    regularizedHGFunCoeff (a.map ((↑) : ℚ → ℂ) : List ℂ) (b.map ((↑) : ℚ → ℂ) : List ℂ) k =
      regularizedHGFunCoeff (a.map ((↑) : ℚ → ℂ) : List ℂ) (b.map ((↑) : ℚ → ℂ) : List ℂ) 0 *
        ((∏ j ∈ Finset.range k, hypergeometricRatio a b 1 j : ℚ) : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [regularizedHGFunCoeff_add_one (cast_ne_neg_natCast hb k), ih, Finset.prod_range_succ,
      Rat.cast_mul, mul_assoc]
    congr 2
    rw [hypergeometricRatio_def]
    simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_natCast,
      cast_shifted_prod]
    ring

/--
**The hypergeometric series sums to the hypergeometric function.** For at most as many upper
parameters as lower ones, lower parameters that are not zero or negative integers, and every
rational `z`: the series with first term one and the ratios `hypergeometricRatio a b z` sums to
`hypergeometric a b z`.
-/
theorem hasSum_hypergeometric {a b : List ℚ} (hcard : a.length ≤ b.length)
    (hb : ∀ q ∈ b, ∀ n : ℕ, q ≠ -(n : ℚ)) (z : ℚ) :
    HasSum (fun k => ((∏ j ∈ Finset.range k, hypergeometricRatio a b z j : ℚ) : ℝ))
      (hypergeometric a b z) := by
  have hradius : (regularizedHGFunSeries (a.map ((↑) : ℚ → ℂ) : List ℂ)
      (b.map ((↑) : ℚ → ℂ) : List ℂ)).radius = ⊤ :=
    radius_regularizedHGFunSeries_eq_top (by simpa using hcard)
  have hseries := (regularizedHGFunSeries (a.map ((↑) : ℚ → ℂ) : List ℂ)
    (b.map ((↑) : ℚ → ℂ) : List ℂ)).hasSum (x := ((z : ℝ) : ℂ)) (by simp [hradius])
  have hzero : regularizedHGFunCoeff (a.map ((↑) : ℚ → ℂ) : List ℂ)
      (b.map ((↑) : ℚ → ℂ) : List ℂ) 0 ≠ 0 := by
    rw [Ne, regularizedHGFunCoeff_eq_zero_iff]
    rintro (⟨j, -, k, hk, -⟩ | ⟨j, hj, m, hm⟩)
    · exact absurd hk (Nat.not_lt_zero k)
    · exact cast_ne_neg_natCast hb m j hj (by simpa using hm)
  have hterm : ∀ k : ℕ,
      ((regularizedHGFunSeries (a.map ((↑) : ℚ → ℂ) : List ℂ)
        (b.map ((↑) : ℚ → ℂ) : List ℂ)) k fun _ => ((z : ℝ) : ℂ)) =
      regularizedHGFunCoeff (a.map ((↑) : ℚ → ℂ) : List ℂ) (b.map ((↑) : ℚ → ℂ) : List ℂ) 0 *
        (((∏ j ∈ Finset.range k, hypergeometricRatio a b z j : ℚ) : ℝ) : ℂ) := by
    intro k
    have hprod : ∏ j ∈ Finset.range k, hypergeometricRatio a b z j =
        z ^ k * ∏ j ∈ Finset.range k, hypergeometricRatio a b 1 j := by
      rw [Finset.prod_congr rfl fun j _ => hypergeometricRatio_eq_mul a b z j,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
      regularizedHGFunCoeff_eq_mul_prod a hb k, hprod]
    push_cast
    rw [smul_eq_mul]
    ring
  have hscaled := (hseries.congr_fun fun k => (hterm k).symm).mul_left
    (regularizedHGFunCoeff (a.map ((↑) : ℚ → ℂ) : List ℂ) (b.map ((↑) : ℚ → ℂ) : List ℂ) 0)⁻¹
  simp only [← mul_assoc, inv_mul_cancel₀ hzero, one_mul] at hscaled
  have hreal := Complex.hasSum_re hscaled
  simp only [Complex.ofReal_re] at hreal
  rw [hypergeometric, div_eq_inv_mul]
  exact hreal

end FloatLib.Numerics
