/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Approximation
public import FloatLib.Numerics.Enclosure.Elementary.Taylor
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Enclosures of series with rational term ratios

Many special functions are sums of series whose consecutive terms have a rational ratio at a
rational argument: the hypergeometric series, and with them the series of the error function,
of the Bessel functions and of the incomplete gamma function. A `RatioSeries` is such a series,
normalized to `term 0 = 1`, with an index `start` from which the ratios are at most `decay < 1`
in magnitude. From there the terms decay geometrically, so the sum is within
`|term n| / (1 - decay)` of its first `n` terms.

* `RatioSeries.partialSum` and `RatioSeries.termAt` are the first `n` terms and term `n`, both
  from one binary splitting.
* `RatioSeries.abs_sub_partialSum_le`: the tail bound, for every real that the series sums to.
* `RatioSeries.enclosure s precision` is an enclosure of the sum at most `2 ^ (1 - precision)`
  wide, and `RatioSeries.converges_enclosure` says that these enclosures converge to every real
  `F` with `HasSum (fun k => s.term k) F`. So a function given by such a series needs one
  statement, that the series sums to it.
* `RatioSeries.ofFactorialDecay` builds the series from a bound `|ratio k| ≤ c / (k + 1)`, as
  the series of an entire function has: the ratios are at most `1 / 2` from `⌈2 c⌉` on.
  `RatioSeries.ofQuadraticDecay` does it from `|ratio k| ≤ c / (k + 1) ^ 2`, with `√⌈2 c⌉`.
-/

@[expose] public section

namespace FloatLib.Numerics.Enclosure

open Filter RationalInterval
open scoped Topology

/--
A series with rational term ratios: `term 0 = 1` and `term (k + 1) = ratio k * term k`, where
from the index `start` on the ratios are at most `decay < 1` in magnitude.
-/
structure RatioSeries where
  /-- The ratio of the terms `k + 1` and `k`. -/
  ratio : Nat → ℚ
  /-- An index from which the ratios are at most `decay` in magnitude. -/
  start : Nat
  /-- A bound below one on the magnitude of the ratios from `start` on. -/
  decay : ℚ
  /-- The bound is not negative. -/
  decay_nonneg : 0 ≤ decay
  /-- The bound is below one. -/
  decay_lt_one : decay < 1
  /-- From `start` on, the ratios are at most `decay` in magnitude. -/
  ratio_le : ∀ k, start ≤ k → |ratio k| ≤ decay

namespace RatioSeries

/-- Term `k` of the series: the product of the first `k` ratios. -/
def term (s : RatioSeries) (k : Nat) : ℚ :=
  ∏ j ∈ Finset.range k, s.ratio j

/-- The composite of the first `n` steps `tail ↦ 1 + ratio k * tail`, by binary splitting. Its
constant is the sum of the first `n` terms and its multiplier is term `n`. -/
def block (s : RatioSeries) (n : Nat) : Taylor.Block :=
  Taylor.split (fun k => Taylor.ratioStep 1 (s.ratio k)) 0 n

/-- The sum of the first `n` terms (`partialSum_eq_sum`). -/
def partialSum (s : RatioSeries) (n : Nat) : ℚ :=
  mkRat (s.block n).constantTerm (s.block n).denominator

/-- Term `n` (`termAt_eq_term`), from the splitting that `partialSum` uses. -/
def termAt (s : RatioSeries) (n : Nat) : ℚ :=
  mkRat (s.block n).coefficient (s.block n).denominator

/-- `partialSum s n` is the sum of the first `n` terms. -/
theorem partialSum_eq_sum (s : RatioSeries) (n : Nat) :
    s.partialSum n = ∑ k ∈ Finset.range n, s.term k := by
  have h := Taylor.ratioSum_eq_sum (fun _ => 1) s.ratio n
  simp only [mul_one] at h
  exact h

/-- `termAt s n` is term `n`. -/
theorem termAt_eq_term (s : RatioSeries) (n : Nat) : s.termAt n = s.term n :=
  Taylor.blockProduct_eq_prod _ (fun _ => 1) s.ratio
    (fun k tail => Taylor.eval_ratioStep 1 (s.ratio k) tail) n

/-- From `start` on, each term is at most `decay` times the one before it in magnitude. -/
theorem abs_term_add_le (s : RatioSeries) {n : Nat} (hn : s.start ≤ n) (j : Nat) :
    |s.term (n + j)| ≤ |s.term n| * s.decay ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : s.term (n + (j + 1)) = s.term (n + j) * s.ratio (n + j) := by
      rw [term, ← Nat.add_assoc, Finset.prod_range_succ]
      rfl
    rw [hstep, abs_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul ih (s.ratio_le _ (by omega)) (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) (pow_nonneg s.decay_nonneg j))

/-- The number of terms of the approximation `n` of the sum: `(start + 1) * (n + 1)`, which is
beyond `start` and grows in steps of `start + 1`. -/
def count (s : RatioSeries) (n : Nat) : Nat :=
  (s.start + 1) * (n + 1)

/-- Every count is at least `start`. -/
theorem start_le_count (s : RatioSeries) (n : Nat) : s.start ≤ s.count n := by
  rw [count]
  nlinarith [Nat.zero_le n, Nat.zero_le s.start]

/-- The bound on what the first `count n` terms leave out: `|term| / (1 - decay)` at that
index. -/
def tailBound (s : RatioSeries) (n : Nat) : ℚ :=
  |s.termAt (s.count n)| / (1 - s.decay)

/-- The tail bounds tend to zero. -/
theorem tendsto_tailBound (s : RatioSeries) :
    Tendsto (fun n => (s.tailBound n : ℝ)) atTop (𝓝 0) := by
  have hdecay : (0 : ℝ) ≤ s.decay := by exact_mod_cast s.decay_nonneg
  have hlt : (s.decay : ℝ) < 1 := by exact_mod_cast s.decay_lt_one
  have hgap : (0 : ℝ) < 1 - s.decay := by linarith
  have hlimit := ((tendsto_pow_atTop_nhds_zero_of_lt_one hdecay hlt).const_mul
    (|(s.term s.start : ℝ)|)).div_const (1 - (s.decay : ℝ))
  rw [mul_zero, zero_div] at hlimit
  refine squeeze_zero (fun n => ?_) (fun n => ?_) hlimit
  · rw [tailBound]
    push_cast
    positivity
  · rw [tailBound, termAt_eq_term]
    push_cast
    have hcount : s.count n = s.start + (s.count n - s.start) :=
      (Nat.add_sub_cancel' (s.start_le_count n)).symm
    have hsteps : n ≤ s.count n - s.start := by
      rw [count]
      have h : s.start + n ≤ (s.start + 1) * (n + 1) := by nlinarith [Nat.zero_le (s.start * n)]
      omega
    have h := Rat.cast_le (K := ℝ).mpr
      (s.abs_term_add_le (le_refl s.start) (s.count n - s.start))
    rw [← hcount] at h
    push_cast at h
    have hpower : (s.decay : ℝ) ^ (s.count n - s.start) ≤ (s.decay : ℝ) ^ n :=
      pow_le_pow_of_le_one hdecay hlt.le hsteps
    refine div_le_div_of_nonneg_right (h.trans ?_) hgap.le
    exact mul_le_mul_of_nonneg_left hpower (abs_nonneg _)

/--
**The tail of a series with decaying ratios.** For every real `F` that the series sums to, the
first `count s n` terms are within `tailBound s n` of `F`.
-/
theorem abs_sub_partialSum_le (s : RatioSeries) {F : ℝ}
    (h : HasSum (fun k => (s.term k : ℝ)) F) (n : Nat) :
    |F - (s.partialSum (s.count n) : ℝ)| ≤ (s.tailBound n : ℝ) := by
  have hdecay : (0 : ℝ) ≤ s.decay := by exact_mod_cast s.decay_nonneg
  have hlt : (s.decay : ℝ) < 1 := by exact_mod_cast s.decay_lt_one
  have htail := (hasSum_nat_add_iff' (s.count n)).mpr h
  have hgeometric := (hasSum_geometric_of_lt_one hdecay hlt).mul_left
    (|(s.term (s.count n) : ℝ)|)
  have hbound := htail.norm_le_of_bounded hgeometric fun j => by
    have hterm := Rat.cast_le (K := ℝ).mpr (s.abs_term_add_le (s.start_le_count n) j)
    push_cast at hterm
    rw [Real.norm_eq_abs, Nat.add_comm j]
    exact hterm
  rw [Real.norm_eq_abs] at hbound
  rw [partialSum_eq_sum, tailBound, termAt_eq_term]
  push_cast
  rw [div_eq_mul_inv]
  exact hbound

/--
An enclosure of the sum of the series, at most `2 ^ (1 - precision)` wide: the partial sum within
its tail bound, at the first number of terms `count s (2 ^ level)` whose bound is at most
`2 ^ -precision`.
-/
def enclosure (s : RatioSeries) (precision : Nat) : RationalInterval :=
  approximate (fun n => s.partialSum (s.count n)) s.tailBound (1 / 2 ^ precision)
    (exists_bound_two_pow_le s.tendsto_tailBound (by positivity))

/--
**The enclosures of a series with decaying ratios converge.** For every real `F` that the series
sums to, the enclosures `s.enclosure` contain `F`, and their endpoints tend to it.
-/
theorem converges_enclosure (s : RatioSeries) {F : ℝ}
    (h : HasSum (fun k => (s.term k : ℝ)) F) : Converges s.enclosure F := by
  refine converges_approximate (s.abs_sub_partialSum_le h) ?_ _
  have hpow : Tendsto (fun n : Nat => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine hpow.congr fun n => ?_
  push_cast
  rw [one_div_pow]

/--
The series with the ratios `ratio`, which are at most `c / (k + 1)` in magnitude, as those of
the series of an entire function are: from the index `⌈2 c⌉` on they are at most `1 / 2`.
-/
def ofFactorialDecay (ratio : Nat → ℚ) (c : ℚ) (h : ∀ k, |ratio k| ≤ c / ((k : ℚ) + 1)) :
    RatioSeries where
  ratio := ratio
  start := ⌈2 * c⌉₊
  decay := 1 / 2
  decay_nonneg := by norm_num
  decay_lt_one := by norm_num
  ratio_le := fun k hk => by
    have hceil : 2 * c ≤ (k : ℚ) := Nat.ceil_le.mp hk
    refine (h k).trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith

/--
The series with the ratios `ratio`, which are at most `c / (k + 1) ^ 2` in magnitude, as those of
`₀F₁` are: from the index `√⌈2 c⌉` on they are at most `1 / 2`.
-/
def ofQuadraticDecay (ratio : Nat → ℚ) (c : ℚ)
    (h : ∀ k, |ratio k| ≤ c / ((k : ℚ) + 1) ^ 2) : RatioSeries where
  ratio := ratio
  start := Nat.sqrt ⌈2 * c⌉₊
  decay := 1 / 2
  decay_nonneg := by norm_num
  decay_lt_one := by norm_num
  ratio_le := fun k hk => by
    have hroot : ⌈2 * c⌉₊ < (k + 1) ^ 2 :=
      (Nat.lt_succ_sqrt' ⌈2 * c⌉₊).trans_le (Nat.pow_le_pow_left (by omega) 2)
    have hceil : 2 * c ≤ ((⌈2 * c⌉₊ : ℕ) : ℚ) := Nat.le_ceil _
    have hsquare : ((⌈2 * c⌉₊ : ℕ) : ℚ) < ((k : ℚ) + 1) ^ 2 := by exact_mod_cast hroot
    refine (h k).trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith

end RatioSeries

end FloatLib.Numerics.Enclosure
