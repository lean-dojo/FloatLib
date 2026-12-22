/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/
module

public import FloatLib.Floats.Formats.DecimalInterchange.Quantize.Runtime

/-!
# Decimal integral rounding

IEEE 754-2019 §§5.3.1 and 5.4.1 use the preferred quantum `max(Q(x), 0)`, so `12.5` rounds to an
integer at quantum `0` and `12e2` keeps quantum `2`. Rounding to the integer grid never increases a
valid finite coefficient, so when the preferred quantum is representable the result fits with no
further precision rounding. A custom layout whose maximum quantum is negative can't store this
preferred quantum, and there this binding returns invalid through `quantizeMagnitude`. Both APIs
preserve the sign of a successful zero result, and only the exact variant signals numerical
inexactness. As for `quantize`, compiled code rounds the quotient of the operand by the unit of the
preferred quantum (`roundToIntegralExact_eq_internal`), so an operand with a nonnegative quantum
exponent forms no power of ten.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange.Arithmetic

/-- Round to an integral decimal value in the supplied rounding direction, signaling inexact.
The mode argument represents the current rounding-direction attribute.
An unrepresentable preferred quantum produces invalid, including on custom layouts. -/
def roundToIntegralExact (f : Format) (mode : RoundingMode) : Datum → Outcome
  | .nan s t p => nanResult f s p t
  | .infinity s => { value := .infinity s }
  | .finite s c q => quantizeMagnitude f mode s ((c : ℚ) * (10 : ℚ) ^ q) (max q 0)

/-- `roundToIntegralExact` with a finite operand rounded by `Internal.quantizeScaled`. -/
def Internal.roundToIntegralExact (f : Format) (mode : RoundingMode) : Datum → Outcome
  | .nan s t p => nanResult f s p t
  | .infinity s => { value := .infinity s }
  | .finite s c q => quantizeScaled f mode s c q (max q 0)

/-- The compiler evaluates `roundToIntegralExact` from the difference of the operand's quantum
exponent and the preferred one: the two definitions are equal. -/
@[csimp] theorem roundToIntegralExact_eq_internal :
    @roundToIntegralExact = @Internal.roundToIntegralExact := by
  funext f mode x
  cases x <;> first | rfl | exact quantizeMagnitude_scaled ..

/-- Integral rounding in a given direction, without signaling inexact. -/
def roundToIntegral (f : Format) (mode : RoundingMode) (x : Datum) : Outcome :=
  let out := roundToIntegralExact f mode x
  { out with status := { out.status with inexact := false } }

/-- Round to the nearest integral value, choosing the even integer at a tie. -/
abbrev roundToIntegralTiesToEven (f : Format) := roundToIntegral f .nearest
/-- Round to the nearest integral value, choosing away from zero at a tie. -/
abbrev roundToIntegralTiesToAway (f : Format) := roundToIntegral f .nearestAway
/-- Round to an integral value toward zero, without signaling inexact. -/
abbrev roundToIntegralTowardZero (f : Format) := roundToIntegral f .towardZero
/-- Round to an integral value toward positive infinity, without signaling inexact. -/
abbrev roundToIntegralTowardPositive (f : Format) := roundToIntegral f .up
/-- Round to an integral value toward negative infinity, without signaling inexact. -/
abbrev roundToIntegralTowardNegative (f : Format) := roundToIntegral f .down

end FloatLib.Floats.Formats.DecimalInterchange.Arithmetic
