/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Exact.Product.Angle
public import FloatLib.Numerics.Exact.Elementary.Runtime
public import FloatLib.Numerics.Enclosure.Rational.Product

/-!
# Enclosures for the hyperbolic tangent of a complex rational

For `a > 0` the parts of `tanh (a + i b)` are quotients with the positive denominator
`cosh 2a + cos 2b`. With `u = exp (-2a)` and `v = exp (-4a)`, the order of a part and a rational
`t` is the sign of a numerator that involves only the small exponentials:

* real part: `(1 - t) - (1 + t) v - 2 t u cos 2b`;
* imaginary part: `2 u sin 2b - t - t v - 2 t u cos 2b`.

So a huge `a` never produces a huge number. The comparators enclose `u` and `v` with
`ElementaryComparison.expLadder 32`: fast binary-grid enclosures of `32 * 2 ^ n` bits at its first
levels, relative to the value where those bits cover the size of `u` or `v` and absolute where they
do not, so that a level bounds a tiny `u` at a cost that does not grow with `a`, and the rational
Taylor enclosures, whose convergence is proved, after them. The comparator of the imaginary part
enters the ladders at `decayLevel t`, the first level with more than `bitsBelowOne |t| + 64` bits,
capped at the last fast level. That start is a heuristic for a part about as small as `u`, as at
a large `a`. It does not supply the bits that a comparison needs: a small part need not have a
small `u`, since at `a = 1` the part tends to zero as `b` does while `u` stays `exp (-2)`. The
comparison and its termination do not depend on the start, since the levels go on until the
numerator is separated from zero.
-/

@[expose] public section

namespace FloatLib.Numerics.TanhComparison

open RationalInterval

/-- The enclosure of `u + cos 2b`, whose sign orders the real part against one. -/
def unitInterval (u cosine : RationalInterval) : RationalInterval :=
  u.add cosine

/-- The enclosure of the numerator `(1 - t) - (1 + t) v - 2 t u cos 2b` of the real part. -/
def reInterval (u v cosine : RationalInterval) (t : ℚ) : RationalInterval :=
  ((point (1 - t)).sub (v.scale (1 + t))).sub ((u.mul cosine).scale (2 * t))

/-- The enclosure of the numerator `2 u sin 2b - t - t v - 2 t u cos 2b` of the imaginary part. -/
def imInterval (u v sine cosine : RationalInterval) (t : ℚ) : RationalInterval :=
  ((((u.mul sine).scale 2).sub (point t)).sub (v.scale t)).sub ((u.mul cosine).scale (2 * t))

/--
The level of `ElementaryComparison.expLadder 32` at which a comparison with a small boundary `t`
starts: the first one with more bits than `|t|` lies below one and 64 more, capped at the last of
the `fastLevels` levels on binary grids, of `32 * 2 ^ (fastLevels - 1)` bits.
-/
def decayLevel (t : ℚ) : Nat :=
  min (((bitsBelowOne |t| + 64) / 32).log2 + 1) (ElementaryComparison.fastLevels - 1)

end FloatLib.Numerics.TanhComparison
