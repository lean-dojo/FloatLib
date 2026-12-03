/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Interval.ElementaryProof
public import FloatLib.Numerics.Enclosure.Rational.Converges

/-!
# Square roots of rational enclosures

`RationalInterval.sqrt interval precision` encloses the square roots of the reals of an interval
with a nonnegative lower end: the lower end of `Interval.sqrtPointBounds` at the lower endpoint
and the upper end at the upper endpoint, each within `2 ^ -precision` of the exact root.

* `contains_sqrt`: it contains the square root of every enclosed real.
* `Converges.sqrt`: square roots of convergent enclosures, at precisions that tend to infinity,
  converge to the square root of the limit.
-/

@[expose] public section

namespace FloatLib.Numerics.RationalInterval

open Filter
open scoped Topology

/-- The square roots of an interval with a nonnegative lower end, on the grid of spacing
`2 ^ -precision`, rounded outward. -/
def sqrt (interval : RationalInterval) (precision : Nat) : RationalInterval :=
  ⟨(Interval.sqrtPointBounds interval.lo precision).lo,
    (Interval.sqrtPointBounds interval.hi precision).hi⟩

/-- The lower end of the square-root bounds of a nonnegative rational is within one grid step
below its square root. -/
theorem sqrtPointBounds_lo_bounds {q : ℚ} (hq : 0 ≤ q) (precision : Nat) :
    ((Interval.sqrtPointBounds q precision).lo : ℝ) ≤ √(q : ℝ) ∧
      √(q : ℝ) - 1 / 2 ^ precision ≤ (Interval.sqrtPointBounds q precision).lo := by
  have hcontains :=
    (Interval.containsReal_some_iff _ _).1 (Interval.containsReal_sqrtPointBounds q precision hq)
  have hwidth : (((Interval.sqrtPointBounds q precision).hi -
      (Interval.sqrtPointBounds q precision).lo : ℚ) : ℝ) ≤
        ((1 / (2 : ℚ) ^ precision : ℚ) : ℝ) := by
    exact_mod_cast Interval.sqrtPointBounds_width_le q precision
  push_cast at hwidth
  exact ⟨hcontains.1, by linarith [hcontains.2]⟩

/-- The upper end of the square-root bounds of a nonnegative rational is within one grid step
above its square root. -/
theorem sqrtPointBounds_hi_bounds {q : ℚ} (hq : 0 ≤ q) (precision : Nat) :
    √(q : ℝ) ≤ (Interval.sqrtPointBounds q precision).hi ∧
      ((Interval.sqrtPointBounds q precision).hi : ℝ) ≤ √(q : ℝ) + 1 / 2 ^ precision := by
  have hcontains :=
    (Interval.containsReal_some_iff _ _).1 (Interval.containsReal_sqrtPointBounds q precision hq)
  have hwidth : (((Interval.sqrtPointBounds q precision).hi -
      (Interval.sqrtPointBounds q precision).lo : ℚ) : ℝ) ≤
        ((1 / (2 : ℚ) ^ precision : ℚ) : ℝ) := by
    exact_mod_cast Interval.sqrtPointBounds_width_le q precision
  push_cast at hwidth
  exact ⟨hcontains.2, by linarith [hcontains.1]⟩

/-- The square root of an interval with a nonnegative lower end contains the square root of
every enclosed real. -/
theorem contains_sqrt {interval : RationalInterval} {x : ℝ} (hx : interval.Contains x)
    (hnonneg : 0 ≤ interval.lo) (precision : Nat) :
    (interval.sqrt precision).Contains (√x) := by
  have hlo : (0 : ℝ) ≤ interval.lo := by exact_mod_cast hnonneg
  have hhi : (0 : ℚ) ≤ interval.hi := by
    have h : (0 : ℝ) ≤ interval.hi := hlo.trans (hx.1.trans hx.2)
    exact_mod_cast h
  exact ⟨(sqrtPointBounds_lo_bounds hnonneg precision).1.trans (Real.sqrt_le_sqrt hx.1),
    (Real.sqrt_le_sqrt hx.2).trans (sqrtPointBounds_hi_bounds hhi precision).1⟩

/-- Square roots of convergent enclosures with nonnegative lower ends, at precisions that tend to
infinity, converge to the square root of the limit. -/
theorem Converges.sqrt {intervals : Nat → RationalInterval} {x : ℝ}
    (h : Converges intervals x) (hnonneg : ∀ n, 0 ≤ (intervals n).lo) {precision : Nat → Nat}
    (hprecision : Tendsto precision atTop atTop) :
    Converges (fun n => (intervals n).sqrt (precision n)) (√x) := by
  have hstep : Tendsto (fun n => (1 : ℝ) / 2 ^ precision n) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n => ((1 : ℝ) / 2) ^ precision n) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hprecision
    simpa [one_div, inv_pow] using hpow
  have hhiNonneg : ∀ n, (0 : ℚ) ≤ (intervals n).hi := fun n => by
    have hlo : (0 : ℝ) ≤ (intervals n).lo := by exact_mod_cast hnonneg n
    have hreal : (0 : ℝ) ≤ (intervals n).hi :=
      hlo.trans ((h.contains n).1.trans (h.contains n).2)
    exact_mod_cast hreal
  refine ⟨fun n => contains_sqrt (h.contains n) (hnonneg n) _, ?_, ?_⟩
  · have hroot : Tendsto (fun n => √x - √((intervals n).lo : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := √x)).sub ((Real.continuous_sqrt.tendsto x).comp h.lo)
    have hradius : Tendsto
        (fun n => √x - √((intervals n).lo : ℝ) + 1 / 2 ^ precision n) atTop (𝓝 0) := by
      simpa using hroot.add hstep
    refine tendsto_of_abs_sub_le (fun n => ?_) hradius
    have hbounds := sqrtPointBounds_lo_bounds (hnonneg n) (precision n)
    have hle := Real.sqrt_le_sqrt (h.contains n).1
    rw [abs_of_nonneg (by simp only [RationalInterval.sqrt]; linarith [hbounds.1])]
    simp only [RationalInterval.sqrt]
    linarith [hbounds.2]
  · have hroot : Tendsto (fun n => √((intervals n).hi : ℝ) - √x) atTop (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto x).comp h.hi).sub (tendsto_const_nhds (x := √x))
    have hradius : Tendsto
        (fun n => √((intervals n).hi : ℝ) - √x + 1 / 2 ^ precision n) atTop (𝓝 0) := by
      simpa using hroot.add hstep
    refine tendsto_of_abs_sub_le (fun n => ?_) hradius
    have hbounds := sqrtPointBounds_hi_bounds (hhiNonneg n) (precision n)
    have hle := Real.sqrt_le_sqrt (h.contains n).2
    rw [abs_of_nonpos (by simp only [RationalInterval.sqrt]; linarith [hbounds.1])]
    simp only [RationalInterval.sqrt]
    linarith [hbounds.2]

end FloatLib.Numerics.RationalInterval
