/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Rational.Runtime

/-!
# Products and prefixed sequences of rational intervals

`RationalInterval.mul` is the four-corner product of two intervals, `divPositive` the quotient
by an interval of positive numbers, and `clamp` the part of an interval between two rationals
that are known to bound the enclosed real. `RationalInterval.prefixed` replaces the first terms
of a sequence of enclosures by others: a slow sequence whose convergence is proved can start with
fast enclosures that are only proved sound, and it still converges (`Converges.prefixed`).
-/

@[expose] public section

namespace FloatLib.Numerics.RationalInterval

/-- The product interval: the least and the greatest of the four endpoint products. -/
def mul (left right : RationalInterval) : RationalInterval :=
  Interval.Exact.mul left right

/--
The quotient by an interval of positive numbers: the product with the interval of the inverses.
-/
def divPositive (numerator denominator : RationalInterval) : RationalInterval :=
  Interval.Exact.div numerator denominator

/-- The part of an interval between two rationals: `[max lo lower, min hi upper]`. -/
def clamp (lower upper : ℚ) (interval : RationalInterval) : RationalInterval :=
  Interval.Exact.intersect interval ⟨lower, upper⟩

/-- The sequence `first` below `count`, and `rest` from there on. -/
def prefixed (first : Nat → RationalInterval) (count : Nat) (rest : Nat → RationalInterval)
    (n : Nat) : RationalInterval :=
  if n < count then first n else rest n

end FloatLib.Numerics.RationalInterval
