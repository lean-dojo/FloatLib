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
one terminates.

A convergent sequence is eventually clear of every rational different from its limit
(`exists_separates`), which is the termination argument of `Comparison.compare`. So the sign of
any expression built from convergent enclosures is decided exactly as soon as the expression is
known not to vanish.
-/

public section

namespace FloatLib.Numerics.RationalInterval

open Filter
open scoped Topology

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
    (hy : right.Contains y) : (left.mul right).Contains (x * y) := by
  have h := Interval.mul_bounds_Icc (left.lo : ℝ) left.hi right.lo right.hi x y hx hy
  constructor
  · simpa [RationalInterval.mul, Interval.minOfFour] using h.1
  · simpa [RationalInterval.mul, Interval.maxOfFour] using h.2

/--
The quotient by an interval with a positive lower end contains the quotient of every pair of
enclosed reals.
-/
theorem contains_divPositive {numerator denominator : RationalInterval} {x y : ℝ}
    (hx : numerator.Contains x) (hy : denominator.Contains y) (hpos : 0 < denominator.lo) :
    (numerator.divPositive denominator).Contains (x / y) := by
  have hlo : (0 : ℝ) < denominator.lo := by exact_mod_cast hpos
  have hy0 : 0 < y := hlo.trans_le hy.1
  rw [div_eq_mul_inv]
  refine contains_mul hx ⟨?_, ?_⟩
  · push_cast
    rw [one_div]
    exact inv_anti₀ hy0 hy.2
  · push_cast
    rw [one_div]
    exact inv_anti₀ hlo hy.1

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
  have hinverse : Converges (fun n => (⟨1 / (right n).hi, 1 / (right n).lo⟩ : RationalInterval))
      (1 / y) := by
    refine ⟨fun n => ?_, ?_, ?_⟩
    · have hlo : (0 : ℝ) < (right n).lo := by exact_mod_cast hpos n
      constructor
      · push_cast
        exact one_div_le_one_div_of_le hy0 (hy.contains n).2
      · push_cast
        exact one_div_le_one_div_of_le hlo (hy.contains n).1
    · have h := (hy.hi.inv₀ hy0.ne').const_mul (1 : ℝ)
      simpa [one_div] using h
    · have h := (hy.lo.inv₀ hy0.ne').const_mul (1 : ℝ)
      simpa [one_div] using h
  have h := hx.mul hinverse
  rw [mul_one_div] at h
  exact h

/-- Enclosures cut down to bounds of the limit converge to it. -/
theorem clamp (h : Converges intervals x) {lower upper : ℚ} (hlower : (lower : ℝ) ≤ x)
    (hupper : x ≤ (upper : ℝ)) : Converges (fun n => (intervals n).clamp lower upper) x := by
  refine ⟨fun n => ?_, ?_, ?_⟩
  · constructor
    · simp only [RationalInterval.clamp]
      push_cast
      exact max_le (h.contains n).1 hlower
    · simp only [RationalInterval.clamp]
      push_cast
      exact le_min (h.contains n).2 hupper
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

end FloatLib.Numerics.RationalInterval
