/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Interval.Exact

/-!
# Executable rational intervals

Nothing here rounds. The endpoints stay rational throughout a calculation, and callers use the
bounds to compare an exact value with rounding boundaries or to establish a unique rounded result.
Soundness over the reals is proved in `Rational.Proof`.

`RationalInterval` is `Interval ℚ`. Both names describe endpoint pairs without enforcing their
order. A reversed pair is empty. Negation sends `[a,b]` to `[-b,-a]`; subtraction adds the
negated right interval. Addition and nonnegative scaling use the endpoint formulas of
`Interval.Exact`.

`RationalInterval` uses the constructor, projections, eliminators and instances of `Interval ℚ`.
For a variable `I : RationalInterval`, write `I.Contains x`
for real membership. For an anonymous pair, write `RationalInterval.Contains ⟨a,b⟩ x`:
field notation on the literal selects the generic `Interval.Contains`, which takes a decoder.

`around`, `add`, `scaleNonnegative` and `squareNonnegative` use `FloatLib.Numerics.Kernel.Q`
for kernel evaluation; `sub` uses it through `add`. Negation uses ordinary rational negation.
The `_def` theorems, including `neg_def`, express the endpoints in ordinary rational notation.
-/

@[expose] public section

namespace FloatLib.Numerics

/-- Closed rational endpoints used to enclose a real value; the endpoints need not be ordered. -/
abbrev RationalInterval := Interval ℚ

namespace RationalInterval

/-- The degenerate interval containing one rational value. -/
def point (x : ℚ) : RationalInterval :=
  dsimp% only [Interval.point] Interval.point x

/--
The interval with endpoints `midpoint - radius` and `midpoint + radius`, for any `radius`. With a
nonnegative radius it is the ball of absolute error `radius` around `midpoint` (`contains_around`).
A negative radius gives reversed endpoints, which is an empty interval.
-/
def around (midpoint radius : ℚ) : RationalInterval :=
  ⟨Kernel.Q.sub midpoint radius, Kernel.Q.add midpoint radius⟩

/-- The endpoints of `around`, in ordinary notation. -/
theorem around_def (midpoint radius : ℚ) :
    around midpoint radius = ⟨midpoint - radius, midpoint + radius⟩ := by
  rw [around, Kernel.Q.sub_eq, Kernel.Q.add_eq]

/-- Negation reverses the endpoints. -/
def neg (interval : RationalInterval) : RationalInterval :=
  ⟨-Interval.hi interval, -Interval.lo interval⟩

/-- The endpoints of a negation, in ordinary notation. -/
theorem neg_def (interval : RationalInterval) : interval.neg = ⟨-interval.hi, -interval.lo⟩ := rfl

/-- Exact endpoint addition. -/
def add (left right : RationalInterval) : RationalInterval :=
  dsimp% only [Interval.Exact.add] Interval.Exact.add left right

/-- The endpoints of a sum, in ordinary notation. -/
theorem add_def (left right : RationalInterval) :
    add left right =
      ⟨Interval.lo left + Interval.lo right, Interval.hi left + Interval.hi right⟩ := by
  rw [add, Kernel.Q.add_eq, Kernel.Q.add_eq]

/-- Exact endpoint subtraction. -/
def sub (left right : RationalInterval) : RationalInterval :=
  add left right.neg

/-- The endpoints of a difference, in ordinary notation. -/
theorem sub_def (left right : RationalInterval) :
    sub left right = ⟨left.lo - right.hi, left.hi - right.lo⟩ := by
  rw [sub, add_def, neg_def]
  simp only [sub_eq_add_neg]

/--
Multiply both endpoints of `interval` by `factor` without exchanging them, for any rational
`factor`. The intended use is a nonnegative factor, where the result encloses `factor * x` for every
enclosed `x` (`contains_scaleNonnegative`). With a negative factor and ordered endpoints the new
lower endpoint is the larger one, and `scale` is the version that exchanges them.
-/
def scaleNonnegative (interval : RationalInterval) (factor : ℚ) : RationalInterval :=
  dsimp% only [Interval.Exact.scaleNonneg] Interval.Exact.scaleNonneg factor interval

/-- The endpoints of a scaled interval, in ordinary notation. -/
theorem scaleNonnegative_def (interval : RationalInterval) (factor : ℚ) :
    interval.scaleNonnegative factor =
      ⟨factor * Interval.lo interval, factor * Interval.hi interval⟩ := by
  rw [scaleNonnegative, Kernel.Q.mul_eq, Kernel.Q.mul_eq]

/-- Exact rational scaling, reversing the endpoints when the factor is negative. -/
def scale (interval : RationalInterval) (factor : ℚ) : RationalInterval :=
  if 0 ≤ factor then interval.scaleNonnegative factor
  else (interval.scaleNonnegative (-factor)).neg

/--
Square an interval known to contain a nonnegative value.

Clamping the lower endpoint at zero avoids squaring a negative error bound. This operation is
used in exponential range reduction, where positivity follows from the function being enclosed.
-/
def squareNonnegative (interval : RationalInterval) : RationalInterval :=
  ⟨Kernel.Q.pow (Kernel.Q.max 0 interval.lo) 2, Kernel.Q.pow interval.hi 2⟩

/-- The endpoints of `squareNonnegative`, in ordinary notation. -/
theorem squareNonnegative_def (interval : RationalInterval) :
    interval.squareNonnegative = ⟨(max 0 interval.lo) ^ 2, interval.hi ^ 2⟩ := by
  unfold squareNonnegative
  rw [Kernel.Q.pow_eq, Kernel.Q.pow_eq, Kernel.Q.max_eq]

/-- Repeated squaring of a nonnegative enclosure. -/
def squareRepeat (interval : RationalInterval) : Nat → RationalInterval
  | 0 => interval
  | n + 1 => squareNonnegative (squareRepeat interval n)

end RationalInterval
end FloatLib.Numerics
