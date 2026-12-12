/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Rational.Runtime
public import FloatLib.Numerics.Enclosure.Interval.ExactProof
public import Mathlib.Basic.Real.Basic


/-!
# Soundness of rational interval operations

`Contains` reads executable rational endpoints as a closed real interval. The arithmetic lemmas
carry membership through each operation, and they assume no floating-point format or rounding
policy.
-/

@[expose] public section

namespace FloatLib.Numerics.RationalInterval

/-- A real value lies between the rational endpoints. -/
def Contains (interval : RationalInterval) (x : ℝ) : Prop :=
  Interval.Brackets (Interval.lo (α := ℚ) interval : ℝ) (Interval.hi (α := ℚ) interval : ℝ) x

/-- With a total rational decoder, real containment is just membership between the endpoints. -/
theorem contains_iff_containsReal (interval : RationalInterval) (x : ℝ) :
    interval.Contains x ↔ interval.ContainsReal some x :=
  (Interval.containsReal_some_iff interval x).symm

/-- Every nonempty interval has ordered rational endpoints. -/
theorem lo_le_hi {interval : RationalInterval} {x : ℝ} (hx : interval.Contains x) :
    interval.lo ≤ interval.hi := by
  exact_mod_cast hx.1.trans hx.2

/-- A point interval contains its exact rational value. -/
theorem contains_point (x : ℚ) : (point x).Contains (x : ℝ) :=
  (contains_iff_containsReal _ _).2 (Interval.containsReal_point x)

/-- An absolute-error estimate gives membership in a midpoint-radius interval. -/
theorem contains_around {x : ℝ} {midpoint radius : ℚ}
    (herror : |x - (midpoint : ℝ)| ≤ (radius : ℝ)) :
    (around midpoint radius).Contains x := by
  rcases abs_le.mp herror with ⟨hlower, hupper⟩
  rw [around_def]
  change ((midpoint - radius : ℚ) : ℝ) ≤ x ∧ x ≤ ((midpoint + radius : ℚ) : ℝ)
  push_cast
  constructor <;> linarith

/-- Swapping and negating the two endpoints agrees with the exact interval kernel. -/
theorem neg_eq_exact_neg (interval : RationalInterval) :
    interval.neg = Interval.Exact.neg interval := by
  rw [neg_def, Interval.Exact.neg, Kernel.Q.neg_eq, Kernel.Q.neg_eq]

/-- Adding the negated right interval gives the same endpoints as exact kernel subtraction. -/
theorem sub_eq_exact_sub (left right : RationalInterval) :
    left.sub right = Interval.Exact.sub left right := by
  rw [sub_def, Interval.Exact.sub, Kernel.Q.sub_eq, Kernel.Q.sub_eq]

/-- Negating an enclosed real value reverses the endpoint inequalities. -/
theorem contains_neg {interval : RationalInterval} {x : ℝ} (hx : interval.Contains x) :
    interval.neg.Contains (-x) := by
  rw [neg_eq_exact_neg, contains_iff_containsReal]
  exact Interval.Exact.containsReal_neg ((contains_iff_containsReal _ _).1 hx)

/-- Addition preserves enclosure. -/
theorem contains_add {left right : RationalInterval} {x y : ℝ}
    (hx : left.Contains x) (hy : right.Contains y) :
    (left.add right).Contains (x + y) :=
  (contains_iff_containsReal _ _).2 (Interval.Exact.containsReal_add
    ((contains_iff_containsReal _ _).1 hx) ((contains_iff_containsReal _ _).1 hy))

/-- Subtraction preserves enclosure. -/
theorem contains_sub {left right : RationalInterval} {x y : ℝ}
    (hx : left.Contains x) (hy : right.Contains y) :
    (left.sub right).Contains (x - y) := by
  rw [sub_eq_exact_sub, contains_iff_containsReal]
  exact Interval.Exact.containsReal_sub ((contains_iff_containsReal _ _).1 hx)
    ((contains_iff_containsReal _ _).1 hy)

/-- A nonnegative rational scale preserves the endpoint inequalities. -/
theorem contains_scaleNonnegative {interval : RationalInterval} {x : ℝ}
    (hx : interval.Contains x) {factor : ℚ} (hfactor : 0 ≤ factor) :
    (interval.scaleNonnegative factor).Contains ((factor : ℝ) * x) :=
  (contains_iff_containsReal _ _).2 (Interval.Exact.containsReal_scaleNonneg hfactor
    ((contains_iff_containsReal _ _).1 hx))

/--
Scaling by any rational factor encloses `factor * x`, and a negative factor exchanges the endpoints.
-/
theorem contains_scale {interval : RationalInterval} {x : ℝ}
    (hx : interval.Contains x) (factor : ℚ) :
    (interval.scale factor).Contains ((factor : ℝ) * x) := by
  unfold scale
  split
  · exact contains_scaleNonnegative hx ‹0 ≤ factor›
  · simpa only [Rat.cast_neg, neg_mul, neg_neg] using
      contains_neg (contains_scaleNonnegative hx (factor := -factor) (by linarith))

/-- Squaring a nonnegative enclosed value preserves enclosure. -/
theorem contains_squareNonnegative {interval : RationalInterval} {x : ℝ}
    (hx : interval.Contains x) (hnonnegative : 0 ≤ x) :
    interval.squareNonnegative.Contains (x ^ 2) := by
  have hlower : max 0 (interval.lo : ℝ) ≤ x := max_le hnonnegative hx.1
  rw [squareNonnegative_def]
  change (((max 0 interval.lo) ^ 2 : ℚ) : ℝ) ≤ x ^ 2 ∧ x ^ 2 ≤ ((interval.hi ^ 2 : ℚ) : ℝ)
  simp only [Rat.cast_pow, Rat.cast_max, Rat.cast_zero]
  exact ⟨pow_le_pow_left₀ (le_max_left _ _) hlower _, pow_le_pow_left₀ hnonnegative hx.2 _⟩

/-- Repeated squaring encloses the corresponding power of a nonnegative real value. -/
theorem contains_squareRepeat {interval : RationalInterval} {x : ℝ}
    (hx : interval.Contains x) (hnonnegative : 0 ≤ x) (n : Nat) :
    (interval.squareRepeat n).Contains (x ^ (2 ^ n)) := by
  induction n with
  | zero => simpa [squareRepeat] using hx
  | succ n ih =>
      simpa [squareRepeat, pow_succ, pow_mul] using
        contains_squareNonnegative ih (pow_nonneg hnonnegative _)

end FloatLib.Numerics.RationalInterval
