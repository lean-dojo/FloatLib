/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Trigonometric.Reduction.Runtime

/-!
# Rational enclosures at rational multiples of pi

We reduce the angle modulo two exactly, before multiplying by an enclosed value of pi. So both the
Taylor argument and the error multiplier stay bounded however large the integer part of the input
is. Uncertainty in pi is part of the radius. For the cosine it is scaled by the size of the
argument as well (`cosPiArgumentError`): the cosine is flat at zero, so at a tiny argument the
error is of the order of the square of the argument, and an enclosure separates `cos (π x)` from
one at a low degree. Nowhere do these operations use a rounded value of pi or an approximate
rational-angle equality test.
-/

@[expose] public section

namespace FloatLib.Numerics.Enclosure

/-- Integer full turns removed from a pi-scaled angle, with upward half ties. -/
def piTurns (argument : ℚ) : Int :=
  ⌊argument / 2 + 1 / 2⌋

/-- Exact reduction of a pi-scaled angle to `[-1, 1)`. -/
def piReduced (argument : ℚ) : ℚ :=
  argument - 2 * (piTurns argument : ℚ)

/-- The Taylor argument: the reduced angle times four times the dyadic quarter period
`trigQuarter`, so a dyadic angle gives a dyadic argument. -/
def piArgument (argument : ℚ) (degree : Nat) : ℚ :=
  4 * piReduced argument * trigQuarter degree

/-- Error introduced by using the rational approximation to pi. -/
def piArgumentError (argument : ℚ) (degree : Nat) : ℚ :=
  4 * |piReduced argument| * ((piQuarter degree).hi - trigQuarter degree)

/-- Combined Taylor remainder and argument uncertainty. -/
def piRadius (argument : ℚ) (degree : Nat) : ℚ :=
  trigRadius (piArgument argument degree) degree + piArgumentError argument degree

/-- Enclose `sin (argument * π)` after exact rational angle reduction. -/
def sinPi (argument : ℚ) (degree : Nat) : RationalInterval :=
  restrictUnit (RationalInterval.around (sinTaylor (piArgument argument degree) degree)
    (piRadius argument degree))

/--
Error that the rational approximation to pi introduces in the cosine: the Lipschitz bound
`piArgumentError`, or `δ (|a| + δ)` for that error `δ` at the Taylor argument `a`, whichever is
smaller. The second is far smaller near a zero argument, where the cosine is flat.
-/
def cosPiArgumentError (argument : ℚ) (degree : Nat) : ℚ :=
  min (piArgumentError argument degree)
    (piArgumentError argument degree *
      (|piArgument argument degree| + piArgumentError argument degree))

/-- Combined Taylor remainder and argument uncertainty of the cosine. -/
def cosPiRadius (argument : ℚ) (degree : Nat) : ℚ :=
  trigRadius (piArgument argument degree) degree + cosPiArgumentError argument degree

/-- Enclose `cos (argument * π)` with the same exact angle reduction. -/
def cosPi (argument : ℚ) (degree : Nat) : RationalInterval :=
  restrictUnit (RationalInterval.around (cosTaylor (piArgument argument degree) degree)
    (cosPiRadius argument degree))

/-- A division-free enclosure of the residual used to compare pi-scaled tangent. -/
def sinPiSubCos (argument boundary : ℚ) (degree : Nat) : RationalInterval :=
  (sinPi argument degree).sub ((cosPi argument degree).scale boundary)

end FloatLib.Numerics.Enclosure
