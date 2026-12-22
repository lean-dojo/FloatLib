/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Rational.Product
public import FloatLib.Numerics.Enclosure.Rational.AffineConvergence
public import FloatLib.Numerics.Enclosure.Rational.Convergence
public import FloatLib.Numerics.Enclosure.Comparison.Proof
public import FloatLib.Numerics.Enclosure.Interval.Bounds
public import Mathlib.Topology.Algebra.Order.Field

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergent sequences of rational enclosures

`Converges intervals x` says that every interval of the sequence contains the real `x` and that
both endpoint sequences tend to `x`. The relation is closed under the interval operations
(`neg`, `add`, `sub`, `scale`, `mul`, `divPositive`, `clamp`), under replacing a finite prefix by
sound enclosures (`prefixed`) and under sampling along indices that tend to infinity (`comp`,
and `comp_two_pow` at the degrees `2 ^ n`). The product and the quotient of two intervals
contain the product and the quotient of the enclosed reals (`contains_mul`,
`contains_divPositive`).

Enclosures of `x` whose widths tend to zero converge to `x` (`of_width`), and a convergent
sequence has an interval as narrow as any positive rational (`exists_width_le`), so a search for
one terminates. For dyadic refinements, `Numerics.tendsto_const_div_two_pow` shows that
`c / 2 ^ n` tends to zero for every real `c`.

A convergent sequence is eventually clear of every rational different from its limit
(`exists_separates`), which is the termination argument of `Comparison.compare`. So the sign of
any expression built from convergent enclosures is decided exactly as soon as the expression is
known not to vanish.
-/

public section

namespace FloatLib.Numerics

open Filter
open scoped Topology

/-- For every real `c`, `c / 2 ^ n` tends to zero as `n` tends to infinity. -/
theorem tendsto_const_div_two_pow (c : ℝ) : Tendsto (fun n : ℕ => c / 2 ^ n) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : 1 < (2 : ℝ))).const_div_atTop c

namespace RationalInterval

/-- Every interval contains `x`, and both endpoint sequences tend to `x`. -/
structure Converges (intervals : Nat → RationalInterval) (x : ℝ) : Prop where
  /-- Every interval contains the limit. -/
  contains : ∀ n, (intervals n).Contains x
  /-- The lower endpoints tend to the limit. -/
  lo : Tendsto (fun n => ((intervals n).lo : ℝ)) atTop (𝓝 x)
  /-- The upper endpoints tend to the limit. -/
  hi : Tendsto (fun n => ((intervals n).hi : ℝ)) atTop (𝓝 x)

/-- The product interval contains the product of every pair of enclosed reals. -/
theorem contains_mul {left right : RationalInterval} {x y : ℝ} (hx : left.Contains x)
    (hy : right.Contains y) : (left.mul right).Contains (x * y) :=
  (contains_iff_containsReal _ _).2 (Interval.Exact.containsReal_mul
    ((contains_iff_containsReal _ _).1 hx) ((contains_iff_containsReal _ _).1 hy))

/--
The quotient by an interval with a positive lower end contains the quotient of every pair of
enclosed reals.
-/
theorem contains_divPositive {numerator denominator : RationalInterval} {x y : ℝ}
    (hx : numerator.Contains x) (hy : denominator.Contains y) (hpos : 0 < denominator.lo) :
    (numerator.divPositive denominator).Contains (x / y) :=
  (contains_iff_containsReal _ _).2 (Interval.Exact.containsReal_div (Or.inr hpos)
    ((contains_iff_containsReal _ _).1 hx) ((contains_iff_containsReal _ _).1 hy))

/-- Clipping preserves a member lying between the clipping bounds. -/
theorem contains_clamp {interval : RationalInterval} {x : ℝ} {lower upper : ℚ}
    (hx : interval.Contains x) (hlower : (lower : ℝ) ≤ x) (hupper : x ≤ (upper : ℝ)) :
    (interval.clamp lower upper).Contains x :=
  (contains_iff_containsReal _ _).2 (Interval.Exact.containsReal_intersect
    ((contains_iff_containsReal _ _).1 hx)
    ((Interval.containsReal_some_iff ⟨lower, upper⟩ x).2 ⟨hlower, hupper⟩))

/-- Clipping bounds the endpoints, even when the resulting interval is empty. -/
theorem clamp_bounds (lower upper : ℚ) (interval : RationalInterval) :
    lower ≤ (interval.clamp lower upper).lo ∧ (interval.clamp lower upper).hi ≤ upper := by
  simp only [clamp, Interval.Exact.intersect_lo, Interval.Exact.intersect_hi]
  exact ⟨le_max_right _ _, min_le_right _ _⟩

namespace Converges

variable {left right intervals : Nat → RationalInterval} {x y : ℝ}

/-- A rational point is a constant convergent sequence. -/
theorem const (q : ℚ) : Converges (fun _ => point q) (q : ℝ) :=
  ⟨fun _ => contains_point q, tendsto_const_nhds, tendsto_const_nhds⟩

/-- Negated enclosures converge to the negated limit. -/
theorem neg (h : Converges intervals x) : Converges (fun n => (intervals n).neg) (-x) :=
  ⟨fun n => contains_neg (h.contains n), tendsto_neg_lo h.hi, tendsto_neg_hi h.lo⟩

/-- Sums of enclosures converge to the sum of the limits. -/
theorem add (hx : Converges left x) (hy : Converges right y) :
    Converges (fun n => (left n).add (right n)) (x + y) :=
  ⟨fun n => contains_add (hx.contains n) (hy.contains n), tendsto_add_lo hx.lo hy.lo,
    tendsto_add_hi hx.hi hy.hi⟩

/-- Differences of enclosures converge to the difference of the limits. -/
theorem sub (hx : Converges left x) (hy : Converges right y) :
    Converges (fun n => (left n).sub (right n)) (x - y) :=
  ⟨fun n => contains_sub (hx.contains n) (hy.contains n), tendsto_sub_lo hx.lo hy.hi,
    tendsto_sub_hi hx.hi hy.lo⟩

/-- Enclosures scaled by a rational converge to the scaled limit. -/
theorem scale (h : Converges intervals x) (factor : ℚ) :
    Converges (fun n => (intervals n).scale factor) ((factor : ℝ) * x) :=
  ⟨fun n => contains_scale (h.contains n) factor, tendsto_scale_lo h.lo h.hi factor,
    tendsto_scale_hi h.lo h.hi factor⟩

/-- Products of enclosures converge to the product of the limits. -/
theorem mul (hx : Converges left x) (hy : Converges right y) :
    Converges (fun n => (left n).mul (right n)) (x * y) := by
  refine ⟨fun n => contains_mul (hx.contains n) (hy.contains n), ?_, ?_⟩
  · have h := ((hx.lo.mul hy.lo).min (hx.lo.mul hy.hi)).min
      ((hx.hi.mul hy.lo).min (hx.hi.mul hy.hi))
    simpa [RationalInterval.mul] using h
  · have h := ((hx.lo.mul hy.lo).max (hx.lo.mul hy.hi)).max
      ((hx.hi.mul hy.lo).max (hx.hi.mul hy.hi))
    simpa [RationalInterval.mul] using h

/-- Quotients by enclosures with positive lower ends converge to the quotient of the limits. -/
theorem divPositive (hx : Converges left x) (hy : Converges right y)
    (hpos : ∀ n, 0 < (right n).lo) :
    Converges (fun n => (left n).divPositive (right n)) (x / y) := by
  have hy0 : 0 < y := lt_of_lt_of_le (by exact_mod_cast hpos 0) (hy.contains 0).1
  have hinverse : Converges (fun n => Interval.Exact.inv (right n)) y⁻¹ := by
    refine ⟨fun n => (contains_iff_containsReal _ _).2
      (Interval.Exact.containsReal_inv (Or.inr (hpos n))
        ((contains_iff_containsReal _ _).1 (hy.contains n))), ?_, ?_⟩
    · simpa using hy.hi.inv₀ hy0.ne'
    · simpa using hy.lo.inv₀ hy0.ne'
  simpa only [RationalInterval.divPositive, RationalInterval.mul, Interval.Exact.div,
    div_eq_mul_inv] using hx.mul hinverse

/-- Enclosures cut down to bounds of the limit converge to it. -/
theorem clamp (h : Converges intervals x) {lower upper : ℚ} (hlower : (lower : ℝ) ≤ x)
    (hupper : x ≤ (upper : ℝ)) : Converges (fun n => (intervals n).clamp lower upper) x := by
  refine ⟨fun n => contains_clamp (h.contains n) hlower hupper, ?_, ?_⟩
  · have hmax := h.lo.max (tendsto_const_nhds (x := (lower : ℝ)))
    rw [max_eq_left hlower] at hmax
    simpa [RationalInterval.clamp] using hmax
  · have hmin := h.hi.min (tendsto_const_nhds (x := (upper : ℝ)))
    rw [min_eq_left hupper] at hmin
    simpa [RationalInterval.clamp] using hmin

/-- Sound enclosures in place of a finite prefix leave the sequence convergent. -/
theorem prefixed (h : Converges intervals x) {first : Nat → RationalInterval} {count : Nat}
    (hfirst : ∀ n, n < count → (first n).Contains x) :
    Converges (RationalInterval.prefixed first count intervals) x := by
  have hev : ∀ᶠ n in atTop, RationalInterval.prefixed first count intervals n = intervals n :=
    eventually_atTop.mpr ⟨count, fun n hn => by simp [RationalInterval.prefixed, not_lt.mpr hn]⟩
  refine ⟨fun n => ?_, ?_, ?_⟩
  · unfold RationalInterval.prefixed
    split
    · exact hfirst n ‹_›
    · exact h.contains n
  · exact h.lo.congr' (hev.mono fun n hn => by simp only [hn])
  · exact h.hi.congr' (hev.mono fun n hn => by simp only [hn])

/-- A choice at every index among finitely many sequences that converge to `x` converges to `x`. -/
theorem select {ι : Type*} {family : ι → Nat → RationalInterval} {members : Finset ι}
    (h : ∀ i ∈ members, Converges (family i) x) {choice : Nat → ι}
    (hchoice : ∀ n, choice n ∈ members) : Converges (fun n => family (choice n) n) x := by
  refine ⟨fun n => (h _ (hchoice n)).contains n, tendsto_def.mpr fun s hs => ?_,
    tendsto_def.mpr fun s hs => ?_⟩
  · filter_upwards [(eventually_all_finset members).mpr fun i hi => (h i hi).lo hs] with n hn
      using hn _ (hchoice n)
  · filter_upwards [(eventually_all_finset members).mpr fun i hi => (h i hi).hi hs] with n hn
      using hn _ (hchoice n)

/-- A convergent sequence sampled along indices that tend to infinity converges. -/
theorem comp (h : Converges intervals x) {index : Nat → Nat}
    (hindex : Tendsto index atTop atTop) : Converges (fun n => intervals (index n)) x :=
  ⟨fun _ => h.contains _, h.lo.comp hindex, h.hi.comp hindex⟩

/-- A convergent sequence sampled at the degrees `2 ^ n` converges. -/
theorem comp_two_pow (h : Converges intervals x) : Converges (fun n => intervals (2 ^ n)) x :=
  h.comp (StrictMono.tendsto_atTop fun _ _ hlt => Nat.pow_lt_pow_right (by decide) hlt)

/-- Enclosures of `x` whose widths tend to zero converge to `x`. -/
theorem of_width (hcontains : ∀ n, (intervals n).Contains x)
    (hwidth : Tendsto (fun n => ((intervals n).hi : ℝ) - (intervals n).lo) atTop (𝓝 0)) :
    Converges intervals x := by
  refine ⟨hcontains, ?_, ?_⟩
  · refine tendsto_of_abs_sub_le (fun n => ?_) hwidth
    rw [abs_of_nonneg (sub_nonneg.mpr (hcontains n).1)]
    linarith [(hcontains n).2]
  · refine tendsto_of_abs_sub_le (fun n => ?_) hwidth
    rw [abs_of_nonpos (sub_nonpos.mpr (hcontains n).2)]
    linarith [(hcontains n).1]

/-- The widths of a convergent sequence tend to zero. -/
theorem tendsto_width (h : Converges intervals x) :
    Tendsto (fun n => ((intervals n).hi : ℝ) - (intervals n).lo) atTop (𝓝 0) := by
  simpa using h.hi.sub h.lo

/-- Some interval of a convergent sequence is as narrow as any positive rational. -/
theorem exists_width_le (h : Converges intervals x) {width : ℚ} (hwidth : 0 < width) :
    ∃ n, (intervals n).hi - (intervals n).lo ≤ width := by
  have hpos : (0 : ℝ) < width := by exact_mod_cast hwidth
  obtain ⟨n, hn⟩ := (h.tendsto_width.eventually (gt_mem_nhds hpos)).exists
  exact ⟨n, by exact_mod_cast hn.le⟩

/-- A convergent sequence is eventually clear of every rational other than its limit. -/
theorem exists_separates (h : Converges intervals x) {boundary : ℚ}
    (hne : x ≠ (boundary : ℝ)) : ∃ n, Enclosure.Comparison.Separates (intervals n) boundary :=
  Enclosure.Comparison.exists_separating boundary hne h.lo h.hi

/-- The comparison of a convergent sequence with a rational is the order of its limit. -/
theorem compare_eq (h : Converges intervals x) {boundary : ℚ}
    (terminates : ∃ n, Enclosure.Comparison.Separates (intervals n) boundary) :
    Enclosure.Comparison.compare intervals boundary terminates = cmp x (boundary : ℝ) :=
  Enclosure.Comparison.compare_eq_real intervals boundary terminates x h.contains

end Converges

end RationalInterval

end FloatLib.Numerics
