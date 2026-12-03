/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Elementary.Image
public import FloatLib.Numerics.Enclosure.Special.Erf
public import FloatLib.Numerics.SpecialFunctions.Erfcx

/-!
# Enclosures of the scaled complementary error function

`Enclosure.erfcx x` are rational enclosures of `Numerics.erfcx x = exp (x²) erfc x` at a rational
`x`, and they converge to it (`converges_erfcx`).

* For `0 ≤ x` they are the products of enclosures of `exp (x²)` and of `erfc x`
  (`erfcxNonneg`). The product loses about `x² / log 2` bits, since `erfc x` is that small. So
  the first enclosures are those of the asymptotic expansion instead (`erfcxAsymptotic`): the
  sum of an even number of its terms and the sum with one more, over `√π x`, cut where the term
  is small enough (`erfcxScan`). They take a few rational operations, and they are sound by
  `Numerics.sum_erfcxTerm_le` and `Numerics.le_sum_erfcxTerm` (`erfcxScan_bounds`).
* For `x < 0` they are `2 exp (x²) - erfcx (-x)`.

Both use the enclosures `Enclosure.expGrid` of the exponential.
-/

@[expose] public section

namespace FloatLib.Numerics.Enclosure

open Filter RationalInterval
open scoped Topology

/-- The sum of the first `count` terms of the asymptotic expansion of `√π y erfcx y` at
`z = 1 / y²`, and the term after them. -/
def erfcxPartial (z : ℚ) (count : ℕ) : ℚ × ℚ :=
  (List.range count).foldl
    (fun (state : ℚ × ℚ) (j : ℕ) => (state.1 + state.2, state.2 * (-((j : ℚ) + 1 / 2) * z)))
    (0, 1)

/-- The partial sum and the next term, in ordinary notation. -/
theorem erfcxPartial_eq (z : ℚ) (count : ℕ) :
    erfcxPartial z count =
      (∑ k ∈ Finset.range count, ∏ j ∈ Finset.range k, (-((j : ℚ) + 1 / 2) * z),
        ∏ j ∈ Finset.range count, (-((j : ℚ) + 1 / 2) * z)) := by
  induction count with
  | zero => simp [erfcxPartial]
  | succ count ih =>
    have hstep : erfcxPartial z (count + 1) =
        ((erfcxPartial z count).1 + (erfcxPartial z count).2,
          (erfcxPartial z count).2 * (-((count : ℚ) + 1 / 2) * z)) := by
      simp only [erfcxPartial, List.range_succ, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
    rw [hstep, ih, Finset.sum_range_succ, Finset.prod_range_succ]

/-- Two more terms of the expansion after `k` of them: the new sum and the new next term. -/
def erfcxStep (z : ℚ) (k : ℕ) (state : ℚ × ℚ) : ℚ × ℚ :=
  (state.1 + state.2 + state.2 * (-((k : ℚ) + 1 / 2) * z),
    state.2 * (-((k : ℚ) + 1 / 2) * z) * (-(((k + 1 : ℕ) : ℚ) + 1 / 2) * z))

/-- A step takes the partial sum of `count` terms to that of `count + 2`. -/
theorem erfcxPartial_add_two (z : ℚ) (count : ℕ) :
    erfcxPartial z (count + 1 + 1) = erfcxStep z count (erfcxPartial z count) := by
  simp only [erfcxPartial, erfcxStep, List.range_succ, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

/-- The partial sum of an even number of terms of the expansion, with the term after it: the
first one from `k` terms on whose next term is at most `tolerance`, or the one after `fuel`
steps of two terms. An asymptotic expansion is cut where its terms are small enough. -/
def erfcxScan (z tolerance : ℚ) : ℕ → ℕ → ℚ × ℚ → ℚ × ℚ
  | 0, _, state => state
  | fuel + 1, k, state =>
      if state.2 ≤ tolerance then state
      else erfcxScan z tolerance fuel (k + 1 + 1) (erfcxStep z k state)

/-- The scan from an even number of terms ends at an even number of terms. -/
theorem erfcxScan_eq (z tolerance : ℚ) (fuel k : ℕ) :
    ∃ count, erfcxScan z tolerance fuel (2 * k) (erfcxPartial z (2 * k)) =
      erfcxPartial z (2 * count) := by
  induction fuel generalizing k with
  | zero => exact ⟨k, rfl⟩
  | succ fuel ih =>
    rw [erfcxScan]
    split_ifs
    · exact ⟨k, rfl⟩
    · rw [← erfcxPartial_add_two]
      exact ih (k + 1)

/--
**The scan of the expansion encloses.** For `0 < y` and `z = 1 / y²`, `√π y erfcx y` is between
the sum that the scan returns and that sum plus the term after it.
-/
theorem erfcxScan_bounds {y : ℝ} (hy : 0 < y) {z : ℚ} (hz : (z : ℝ) = 1 / y ^ 2)
    (tolerance : ℚ) (fuel : ℕ) :
    ((erfcxScan z tolerance fuel 0 (0, 1)).1 : ℝ) ≤ √Real.pi * y * Numerics.erfcx y ∧
      √Real.pi * y * Numerics.erfcx y ≤
        ((erfcxScan z tolerance fuel 0 (0, 1)).1 : ℝ) +
          ((erfcxScan z tolerance fuel 0 (0, 1)).2 : ℝ) := by
  obtain ⟨count, hcount⟩ :
      ∃ count, erfcxScan z tolerance fuel 0 (0, 1) = erfcxPartial z (2 * count) :=
    erfcxScan_eq z tolerance fuel 0
  have hterm : ∀ n : ℕ, ((∏ j ∈ Finset.range n, (-((j : ℚ) + 1 / 2) * z) : ℚ) : ℝ) =
      Numerics.erfcxTerm y n := fun n => by
    simp only [Numerics.erfcxTerm]
    push_cast
    rw [hz]
    simp only [mul_one_div]
  have hsum : ∀ n : ℕ,
      ((∑ k ∈ Finset.range n, ∏ j ∈ Finset.range k, (-((j : ℚ) + 1 / 2) * z) : ℚ) : ℝ) =
        ∑ k ∈ Finset.range n, Numerics.erfcxTerm y k := fun n => by
    rw [Rat.cast_sum]
    exact Finset.sum_congr rfl fun k _ => hterm k
  have hupper := Numerics.le_sum_erfcxTerm hy count
  rw [Finset.sum_range_succ] at hupper
  rw [hcount, erfcxPartial_eq, hsum, hterm]
  exact ⟨Numerics.sum_erfcxTerm_le hy count, hupper⟩

/-- An enclosure of `erfcx x` for `0 < x` from its asymptotic expansion: the sum of an even
number of terms and the sum with one more, over `2 x`, over an enclosure of `√(π / 4)`. The
scan stops where the next term is at most `2 ^ -(n + 4)`, or at the end of its fuel within the
first `x²` terms. The two sums enclose the value either way. -/
def erfcxAsymptotic (x : ℚ) (n : ℕ) : RationalInterval :=
  let sums := erfcxScan (1 / x ^ 2) (1 / 2 ^ (n + 4)) (x.num.natAbs ^ 2 / x.den ^ 2 / 2 + 1) 0
    (0, 1)
  (⟨sums.1 / (2 * x), (sums.1 + sums.2) / (2 * x)⟩ : RationalInterval).divPositive
    (sqrtPiQuarter (n + 4))

/-- For `0 < x`, the enclosures of the asymptotic expansion contain `erfcx x`. -/
theorem contains_erfcxAsymptotic {x : ℚ} (hx : 0 < x) (n : ℕ) :
    (erfcxAsymptotic x n).Contains (Numerics.erfcx x) := by
  have hreal : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hz : ((1 / x ^ 2 : ℚ) : ℝ) = 1 / (x : ℝ) ^ 2 := by push_cast; rfl
  have hbounds := erfcxScan_bounds hreal hz (1 / 2 ^ (n + 4))
    (x.num.natAbs ^ 2 / x.den ^ 2 / 2 + 1)
  have hpositive : 0 < √(Real.pi / 4) := Real.sqrt_pos.mpr (by positivity)
  have hvalue : √(Real.pi / 4) * Numerics.erfcx x =
      √Real.pi * x * Numerics.erfcx x / (2 * x) := by
    rw [Real.sqrt_div Real.pi_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    field_simp
  have hnumerator : (⟨(erfcxScan (1 / x ^ 2) (1 / 2 ^ (n + 4))
      (x.num.natAbs ^ 2 / x.den ^ 2 / 2 + 1) 0 (0, 1)).1 / (2 * x),
      ((erfcxScan (1 / x ^ 2) (1 / 2 ^ (n + 4))
        (x.num.natAbs ^ 2 / x.den ^ 2 / 2 + 1) 0 (0, 1)).1 +
        (erfcxScan (1 / x ^ 2) (1 / 2 ^ (n + 4))
          (x.num.natAbs ^ 2 / x.den ^ 2 / 2 + 1) 0 (0, 1)).2) / (2 * x)⟩ :
        RationalInterval).Contains (√(Real.pi / 4) * Numerics.erfcx x) := by
    rw [hvalue]
    constructor
    · push_cast
      exact div_le_div_of_nonneg_right hbounds.1 (by positivity)
    · push_cast
      exact div_le_div_of_nonneg_right hbounds.2 (by positivity)
  have h := contains_divPositive hnumerator (converges_sqrtPiQuarter.contains (n + 4))
    (sqrtPiQuarter_lo_pos (n + 4))
  rwa [mul_div_cancel_left₀ _ hpositive.ne'] at h

/-- Enclosures of `erfcx x` for `0 ≤ x`: the products of enclosures of `exp (x²)` and of
`erfc x`, and those of the asymptotic expansion at the indices below `5 ⌊x²⌋ / 4 - 6`, which
the expansion can reach: its least term is about `exp (-x²)`. -/
def erfcxNonneg (x : ℚ) : ℕ → RationalInterval :=
  prefixed (erfcxAsymptotic x) (5 * (x.num.natAbs ^ 2 / x.den ^ 2) / 4 - 6)
    (fun n => (expGrid (x ^ 2) n).mul (erfc x n))

/-- For `0 ≤ x` the enclosures `erfcxNonneg x` converge to `erfcx x`. -/
theorem converges_erfcxNonneg {x : ℚ} (hx : 0 ≤ x) :
    Converges (erfcxNonneg x) (Numerics.erfcx x) := by
  have hproduct := (converges_expGrid (x ^ 2)).mul (converges_erfc x)
  have hvalue : Real.exp ((x ^ 2 : ℚ) : ℝ) * Numerics.erfc x = Numerics.erfcx x := by
    rw [Numerics.erfcx]
    push_cast
    rfl
  rw [hvalue] at hproduct
  refine hproduct.prefixed fun n hn => ?_
  rcases hx.eq_or_lt with rfl | hpos
  · simp at hn
  · exact contains_erfcxAsymptotic hpos n

/-- Enclosures of `erfcx x` at every rational `x`: `erfcxNonneg x` for `0 ≤ x`, and
`2 exp (x²) - erfcx (-x)` for `x < 0`. -/
def erfcx (x : ℚ) (n : ℕ) : RationalInterval :=
  if x < 0 then ((expGrid (x ^ 2) n).scale 2).sub (erfcxNonneg (-x) n) else erfcxNonneg x n

/--
**The enclosures of the scaled complementary error function converge.** At every rational `x`,
the enclosures `Enclosure.erfcx x` contain `erfcx x`, and their endpoints tend to it.
-/
theorem converges_erfcx (x : ℚ) : Converges (erfcx x) (Numerics.erfcx x) := by
  unfold erfcx
  by_cases hneg : x < 0
  · simp only [hneg, ↓reduceIte]
    have h := ((converges_expGrid (x ^ 2)).scale 2).sub
      (converges_erfcxNonneg (x := -x) (by linarith))
    have hreflect := Numerics.erfcx_neg (-(x : ℝ))
    rw [neg_neg, neg_sq] at hreflect
    have hvalue : ((2 : ℚ) : ℝ) * Real.exp ((x ^ 2 : ℚ) : ℝ) - Numerics.erfcx ((-x : ℚ) : ℝ) =
        Numerics.erfcx x := by
      push_cast
      rw [hreflect]
    rwa [hvalue] at h
  · simp only [hneg, ↓reduceIte]
    exact converges_erfcxNonneg (not_lt.mp hneg)

end FloatLib.Numerics.Enclosure
