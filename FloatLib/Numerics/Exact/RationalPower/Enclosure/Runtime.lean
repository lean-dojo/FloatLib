/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Elementary.BinaryGridRuntime

/-!
# Logarithm bounds for rational powers

For a positive base and target, `base ^ exponent` lies below the target exactly when
`exponent * log base - log target` is negative. Enclosures of the two logarithms give an
enclosure of this difference, and refining them narrows it, so a comparison never needs an
integer power of the base or of the target. `logDifference` takes them from the logarithm ladders
of the base and of the target (`Enclosure.logLadder`): binary-grid enclosures of doubling
precision first, whose series run on the grid, so that a target such as `1 + 2 ^ -16382` or a
boundary plus one near `2 ^ 16384` costs no series of its own length, and the rational series of
doubling degree after them.

The same holds for `base ^ exponent * 2 ^ shift`, whose logarithm difference
`exponent * log base + shift * log 2 - log target` (`logScaledDifference`) never needs the power of
two either, however large `shift` is.

The interval can separate a nonzero difference from zero, but it can't certify equality.
`RationalPower.powEq` and `RationalPower.scaledPowEq` decide that.
-/

@[expose] public section

namespace FloatLib.Numerics.RationalPower

/--
Enclosures of the logarithm of a power divided by a target, `exponent * log base - log target`, for
a positive base and target: the logarithm ladder of the base from `bits` bits, scaled by the
exponent, minus that of the target, level by level.
-/
def logDifference (bits : Nat) (base exponent target : ℚ) (level : Nat) : RationalInterval :=
  ((Enclosure.logLadder bits base level).scale exponent).sub (Enclosure.logLadder bits target level)

/--
Enclose the logarithm of `base ^ exponent * 2 ^ shift` divided by a target,
`exponent * log base + shift * log 2 - log target`, for positive base and target.
-/
def logScaledDifference (base exponent shift target : ℚ) (degree : Nat) : RationalInterval :=
  (((Enclosure.log base degree).scale exponent).add ((Enclosure.log 2 degree).scale shift)).sub
    (Enclosure.log target degree)

end FloatLib.Numerics.RationalPower
