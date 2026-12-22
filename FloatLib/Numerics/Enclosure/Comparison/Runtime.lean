/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Rational.Runtime
public import FloatLib.Numerics.Order.Search.Runtime

/-!
# Adaptive comparison with rational enclosures

Everything in the search is rational arithmetic. Its termination argument is a proposition, so it's
erased from executable code. Callers supply a sequence of increasingly accurate intervals and a
proof that some interval excludes the boundary, and real containment is used on its own to prove the
returned ordering correct.

A sequence can start with enclosures that are only proved sound, such as binary-grid ones, whose
series do not grow with the length of the rational they enclose (`RationalInterval.prefixed`).
`startBits` is the precision of the first of `probeLevels` such enclosures of doubling precision
that the comparisons with logarithms try before their exact series.
-/

@[expose] public section

namespace FloatLib.Numerics.Enclosure.Comparison

/-- An interval lies strictly on one side of a rational boundary. -/
def Separates (interval : RationalInterval) (boundary : ℚ) : Prop :=
  interval.hi < boundary ∨ boundary < interval.lo

instance (interval : RationalInterval) (boundary : ℚ) :
    Decidable (Separates interval boundary) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Search for the first separating interval and return whether it lies below or above the
boundary. -/
def compare (intervals : Nat → RationalInterval) (boundary : ℚ)
    (terminates : ∃ n, Separates (intervals n) boundary) : Ordering :=
  let interval := intervals (findWithPrefix (fun n => Separates (intervals n) boundary)
    terminates 16)
  if interval.hi < boundary then .lt else .gt

/--
The precision, in bits relative to the size of the compared value, of the first binary-grid
enclosure that a comparison with the rational `q` tries: 32 more than the lesser of the bit length
of its numerator and the binary logarithm of its denominator. For a binary number `m * 2 ^ -k` with
an odd `m` of fewer than `k` bits that is the bit length of `m` plus 32, so a tiny rounding boundary
asks for the bits of its significand and not for those of its exponent.
-/
def startBits (q : ℚ) : Nat :=
  min (q.num.natAbs.log2 + 1) q.den.log2 + 32

/--
The number of binary-grid enclosures, from `startBits` and doubling the precision, that
`ElementaryComparison.compareLog` and `RationalPower.searchCompare` try before their exact series:
the last has 128 times the bits of the first.
-/
def probeLevels : Nat := 8

end FloatLib.Numerics.Enclosure.Comparison
