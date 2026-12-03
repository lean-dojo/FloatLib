/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Rational.Converges
public import FloatLib.Numerics.Order.Search.Proof
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Enclosures from approximations with an error bound

Many real numbers come with rational approximations `value n` and a rational bound `bound n` on
the error of each: the partial sums of a series with a bound on its tail, for instance. When the
bound tends to zero, they give an enclosure as narrow as we like. `Enclosure.approximate` picks
the first index `2 ^ level` whose bound is at most a given width and returns the ball of that
radius around the approximation. Doubling the index keeps the search short, and only the bound is
evaluated during it.

* `contains_approximate`: the enclosure contains every real that the approximations bound.
* `approximate_width_le`: it is at most twice the requested width wide.
* `converges_approximate`: at widths that tend to zero these enclosures converge to the real, in
  the sense of `RationalInterval.Converges`, which is what `AlgebraicRounding.roundLimit` rounds.

* `converges_of_width_le`: enclosures of a real whose enclosure `n` is at most `c / 2 ^ n` wide
  converge to it.

The search ends because some bound is small enough. `approximate` takes that as a proof, and
`exists_bound_two_pow_le` supplies it from the limit of the bounds.

`Enclosure.narrow` does the same for a sequence of enclosures that is already there: it returns
the first one, at the indices `start + 1`, `2 (start + 1)`, `4 (start + 1)`, and so on, that is
at most a given width wide (`narrow_width_le`). A convergent sequence has one
(`exists_width_two_pow_le`).
-/

@[expose] public section

namespace FloatLib.Numerics.Enclosure

open Filter RationalInterval
open scoped Topology

/--
The ball of radius `bound n` around `value n` at the first index `n = 2 ^ level` with
`bound n ≤ width`. `terminates` says that there is such an index.
-/
def approximate (value bound : Nat → ℚ) (width : ℚ)
    (terminates : ∃ level, bound (2 ^ level) ≤ width) : RationalInterval :=
  let level := findLeast (fun level => bound (2 ^ level) ≤ width) terminates
  around (value (2 ^ level)) (bound (2 ^ level))

/-- Bounds that tend to zero are at most any positive width at some index `2 ^ level`. -/
theorem exists_bound_two_pow_le {bound : Nat → ℚ}
    (hbound : Tendsto (fun n => (bound n : ℝ)) atTop (𝓝 0)) {width : ℚ} (hwidth : 0 < width) :
    ∃ level, bound (2 ^ level) ≤ width := by
  have htwo : Tendsto (fun n : Nat => 2 ^ n) atTop atTop :=
    StrictMono.tendsto_atTop fun _ _ hlt => Nat.pow_lt_pow_right (by decide) hlt
  have hpos : (0 : ℝ) < width := by exact_mod_cast hwidth
  obtain ⟨level, hlevel⟩ := ((hbound.comp htwo).eventually (gt_mem_nhds hpos)).exists
  have hle : ((bound (2 ^ level) : ℚ) : ℝ) ≤ (width : ℝ) := hlevel.le
  exact ⟨level, by exact_mod_cast hle⟩

/-- The index that `approximate` selects has a bound of at most the width. -/
theorem bound_findLeast_le (bound : Nat → ℚ) (width : ℚ)
    (terminates : ∃ level, bound (2 ^ level) ≤ width) :
    bound (2 ^ findLeast (fun level => bound (2 ^ level) ≤ width) terminates) ≤ width := by
  have h := Nat.find_spec terminates
  rwa [← findLeast_eq_find] at h

/-- `approximate` contains every real within `bound n` of `value n` for all `n`. -/
theorem contains_approximate {value bound : Nat → ℚ} {x : ℝ}
    (hvalue : ∀ n, |x - value n| ≤ bound n) (width : ℚ)
    (terminates : ∃ level, bound (2 ^ level) ≤ width) :
    (approximate value bound width terminates).Contains x :=
  contains_around (hvalue _)

/-- `approximate` is at most twice the requested width wide. -/
theorem approximate_width_le (value bound : Nat → ℚ) (width : ℚ)
    (terminates : ∃ level, bound (2 ^ level) ≤ width) :
    (approximate value bound width terminates).hi -
      (approximate value bound width terminates).lo ≤ 2 * width := by
  have h := bound_findLeast_le bound width terminates
  unfold approximate
  rw [around_def]
  dsimp only
  linarith

/--
Approximations with an error bound, taken at widths that tend to zero, give enclosures that
converge to the real they approximate.
-/
theorem converges_approximate {value bound : Nat → ℚ} {x : ℝ}
    (hvalue : ∀ n, |x - value n| ≤ bound n) {width : Nat → ℚ}
    (hwidth : Tendsto (fun n => (width n : ℝ)) atTop (𝓝 0))
    (terminates : ∀ n, ∃ level, bound (2 ^ level) ≤ width n) :
    Converges (fun n => approximate value bound (width n) (terminates n)) x := by
  refine Converges.of_width (fun n => contains_approximate hvalue _ _) ?_
  have hupper : Tendsto (fun n => 2 * (width n : ℝ)) atTop (𝓝 0) := by
    simpa using hwidth.const_mul 2
  refine squeeze_zero (fun n => ?_) (fun n => ?_) hupper
  · have h := contains_approximate hvalue (width n) (terminates n)
    linarith [h.1, h.2]
  · have h := approximate_width_le value bound (width n) (terminates n)
    have hreal : (((approximate value bound (width n) (terminates n)).hi -
        (approximate value bound (width n) (terminates n)).lo : ℚ) : ℝ) ≤
          ((2 * width n : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at hreal
    exact hreal

/-- Enclosures of `x` of which enclosure `n` is at most `c / 2 ^ n` wide converge to `x`. -/
theorem converges_of_width_le {intervals : Nat → RationalInterval} {x : ℝ} (c : ℝ)
    (h : ∀ n, (intervals n).Contains x ∧
      ((intervals n).hi : ℝ) - ((intervals n).lo : ℝ) ≤ c / 2 ^ n) :
    Converges intervals x := by
  refine Converges.of_width (fun n => (h n).1) ?_
  have hpow : Tendsto (fun n : Nat => c / 2 ^ n) atTop (𝓝 0) := by
    have hhalf := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul c
    rw [mul_zero] at hhalf
    refine hhalf.congr fun n => ?_
    rw [one_div_pow]
    ring
  refine squeeze_zero (fun n => ?_) (fun n => (h n).2) hpow
  have hcontains := (h n).1
  linarith [hcontains.1, hcontains.2]

/--
The first enclosure of the sequence, among those at the indices `2 ^ level * (start + 1)`, that
is at most `width` wide. `terminates` says that there is one.
-/
def narrow (intervals : Nat → RationalInterval) (width : ℚ) (start : Nat)
    (terminates : ∃ level, (intervals (2 ^ level * (start + 1))).hi -
      (intervals (2 ^ level * (start + 1))).lo ≤ width) : RationalInterval :=
  let first := intervals (start + 1)
  if first.hi - first.lo ≤ width then first
  else
    intervals (2 ^ findLeast (fun level => (intervals (2 ^ level * (start + 1))).hi -
      (intervals (2 ^ level * (start + 1))).lo ≤ width) terminates * (start + 1))

/-- A convergent sequence has an enclosure of at most any positive width at one of the indices
`2 ^ level * (start + 1)`. -/
theorem exists_width_two_pow_le {intervals : Nat → RationalInterval} {x : ℝ}
    (h : Converges intervals x) {width : ℚ} (hwidth : 0 < width) (start : Nat) :
    ∃ level, (intervals (2 ^ level * (start + 1))).hi -
      (intervals (2 ^ level * (start + 1))).lo ≤ width := by
  have hindex : Tendsto (fun level : Nat => 2 ^ level * (start + 1)) atTop atTop := by
    refine StrictMono.tendsto_atTop fun a b hab => ?_
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) hab) (Nat.succ_pos _)
  exact (h.comp hindex).exists_width_le hwidth

/-- What `narrow` returns is one of the enclosures, and it is at most `width` wide. -/
theorem narrow_spec (intervals : Nat → RationalInterval) (width : ℚ) (start : Nat)
    (terminates : ∃ level, (intervals (2 ^ level * (start + 1))).hi -
      (intervals (2 ^ level * (start + 1))).lo ≤ width) :
    ∃ n, narrow intervals width start terminates = intervals n ∧
      (intervals n).hi - (intervals n).lo ≤ width := by
  unfold narrow
  dsimp only
  split_ifs with hfirst
  · exact ⟨start + 1, rfl, hfirst⟩
  · have h := Nat.find_spec terminates
    rw [← findLeast_eq_find] at h
    exact ⟨_, rfl, h⟩

/-- `narrow` is at most the requested width wide. -/
theorem narrow_width_le (intervals : Nat → RationalInterval) (width : ℚ) (start : Nat)
    (terminates : ∃ level, (intervals (2 ^ level * (start + 1))).hi -
      (intervals (2 ^ level * (start + 1))).lo ≤ width) :
    (narrow intervals width start terminates).hi -
      (narrow intervals width start terminates).lo ≤ width := by
  obtain ⟨n, hn, hwidth⟩ := narrow_spec intervals width start terminates
  rw [hn]
  exact hwidth

/-- `narrow` contains every real that all the enclosures contain. -/
theorem contains_narrow {intervals : Nat → RationalInterval} {x : ℝ}
    (hcontains : ∀ n, (intervals n).Contains x) (width : ℚ) (start : Nat)
    (terminates : ∃ level, (intervals (2 ^ level * (start + 1))).hi -
      (intervals (2 ^ level * (start + 1))).lo ≤ width) :
    (narrow intervals width start terminates).Contains x := by
  obtain ⟨n, hn, -⟩ := narrow_spec intervals width start terminates
  rw [hn]
  exact hcontains n

end FloatLib.Numerics.Enclosure
