/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/
module

public import FloatLib.Floats.Formats.BinaryInterchange.Status.Runtime
public import FloatLib.Floats.Formats.DecimalInterchange.Conversion.Format.Runtime -- shake: keep (public reexport)

/-!
# Numeric conversion between binary and decimal interchange

Converting between binary and decimal never rounds twice. In both directions the finite input is
evaluated as an exact rational and then rounded once to the destination. Going to decimal, an exact
result prefers quantum zero, so you get the representable cohort member whose quantum is closest
to zero, and an inexact result gets the least quantum from decimal projection. Going to binary, we
use the binary rational kernels. Nearest-away is the one exception: it rounds the exact rational
to the destination binary grid first and then hands that dyadic to the binary encoder.

Zeros and infinities keep their signs. NaNs are quieted, and they raise invalid if and only if they
were signaling. We read the diagnostic payload as a natural number, keep it when it fits the
destination, and replace it by zero when it doesn't. That is our choice of payload, and we don't
claim that IEEE 754 specifies a unique payload when narrowing.

Decimal destinations detect tininess before rounding. Binary destinations follow the library
convention, tininess after rounding to the destination precision with an unbounded exponent range,
and they share the constants for the binary midpoint and predecessor with the scalar status
implementation.

## References

* IEEE 754-2019, §§4.3, 5.2, 5.4.2, 6.2, 7.4 and 7.5.
* ISO/IEC JTC1/SC22/WG14, N2596, §5.2.4.2.3, preferred quantum exponents:
  <https://www.open-std.org/jtc1/sc22/wg14/www/docs/n2596.pdf>.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange.Conversion

open FloatLib.Floats.Formats

/-- Extract the diagnostic payload of an IEEE binary NaN, excluding its quiet bit. -/
def binaryPayload {fmt : BinaryInterchange.FloatFormat} (x : BinaryInterchange.Model fmt) : Nat :=
  BinaryInterchange.Model.fracField x % (2 ^ (fmt.fracWidth - 1))

/-- Convert a binary model to a decimal datum. Exact finite results prefer quantum zero,
and a zero keeps its source sign. Custom binary models convert through their descriptors,
but the IEEE class guarantees hold only for IEEE source formats. -/
def fromBinary {fmt : BinaryInterchange.FloatFormat} (target : Format) (mode : RoundingMode)
    (x : BinaryInterchange.Model fmt) : Outcome :=
  match BinaryInterchange.Model.toRat? x with
  | some value => project target mode value 0 (BinaryInterchange.Model.signBit x)
  | none =>
      if BinaryInterchange.Model.isNaN x then
        Arithmetic.nanResult target (BinaryInterchange.Model.signBit x) (binaryPayload x)
          (BinaryInterchange.Model.isSignaling x)
      else
        { value := .infinity (BinaryInterchange.Model.signBit x) }

/-- Encode a quiet binary NaN with its sign and a fitting natural-number payload.
`toBinary` uses this only for an IEEE destination. -/
def binaryNaN (fmt : BinaryInterchange.FloatFormat) (negative : Bool) (payload : Nat) :
    BinaryInterchange.Model fmt :=
  let quiet := 2 ^ (fmt.fracWidth - 1)
  BinaryInterchange.Model.ofFields fmt negative fmt.expAllOnesNat
    (quiet + if payload < quiet then payload else 0)

/-- Binary grid exponent for a rational magnitude, bounded below by the subnormal quantum. -/
def binaryQuantum (fmt : BinaryInterchange.FloatFormat) (magnitude : ℚ) : Int :=
  max fmt.minSubnormalExponent
    (Numerics.RationalBinary.floorLog2 magnitude.num.natAbs magnitude.den - fmt.fracWidth)

/-- Round to nearest, ties away, on the destination's binary grid. The significand can
reach `2^precision` after a carry, and that value is still representable unless it overflows. -/
def binaryNearestAwayDyadic (fmt : BinaryInterchange.FloatFormat) (negative : Bool)
    (magnitude : ℚ) : Numerics.Dyadic :=
  let exponent := binaryQuantum fmt magnitude
  { negative
    significand := RoundingMode.nearestAway.roundMagnitude negative
      (magnitude / (2 : ℚ) ^ exponent)
    exponent }

/-- Round a sign and a nonnegative rational magnitude, as `toBinary` supplies them,
into the binary destination. -/
def roundBinaryMagnitude (fmt : BinaryInterchange.FloatFormat) (mode : RoundingMode)
    (negative : Bool) (magnitude : ℚ) : BinaryInterchange.Model fmt :=
  let num := magnitude.num.natAbs
  let den := magnitude.den
  match mode with
  | .nearest =>
      BinaryInterchange.Model.Internal.Directed.roundRat fmt .nearest negative num den
  | .nearestAway =>
      BinaryInterchange.Model.roundDyadic fmt (binaryNearestAwayDyadic fmt negative magnitude)
  | .towardZero =>
      BinaryInterchange.Model.Internal.Directed.roundRat fmt .towardZero negative num den
  | .up =>
      BinaryInterchange.Model.Internal.Directed.roundRat fmt .up negative num den
  | .down =>
      BinaryInterchange.Model.Internal.Directed.roundRat fmt .down negative num den

/-- Whether a directed conversion increases a nonzero magnitude. Nearest modes
use midpoint rules and give `false` here. -/
def binaryRoundsAway (mode : RoundingMode) (negative : Bool) : Bool :=
  match mode with
  | .up => !negative
  | .down => negative
  | .nearest | .nearestAway | .towardZero => false

/-- IEEE overflow test: the precision-rounded unbounded result against the exponent limit.
The largest finite significand of an IEEE binary layout is odd, so both nearest modes
overflow at the upper midpoint itself. -/
def binaryOverflow (fmt : BinaryInterchange.FloatFormat) (mode : RoundingMode)
    (negative : Bool) (magnitude : ℚ) : Bool :=
  match mode with
  | .nearest | .nearestAway =>
      decide ((BinaryInterchange.Model.overflowMidpoint fmt).toRat ≤ magnitude)
  | .towardZero | .up | .down =>
      if binaryRoundsAway mode negative then
        decide ((BinaryInterchange.Model.maxFiniteDyadic fmt).toRat < magnitude)
      else
        decide ((BinaryInterchange.Model.overflowLimit fmt).toRat ≤ magnitude)

/-- Tininess after precision rounding, including exact values that deliver the smallest
normal but whose rounding with an unbounded exponent range is still tiny. -/
def binaryTiny (fmt : BinaryInterchange.FloatFormat) (mode : RoundingMode)
    (negative : Bool) (magnitude : ℚ) (rounded : BinaryInterchange.Model fmt) : Bool :=
  BinaryInterchange.Model.isTinyAfterRounding rounded ||
    match mode with
    | .nearest | .nearestAway =>
        decide (magnitude < (BinaryInterchange.Model.underflowMidpoint fmt).toRat)
    | .towardZero | .up | .down =>
        if binaryRoundsAway mode negative then
          decide (magnitude ≤ (BinaryInterchange.Model.underflowPredecessor fmt).toRat)
        else
          decide (magnitude < (BinaryInterchange.Model.minNormalDyadic fmt).toRat)

/-- Default binary conversion flags, using exact rational comparisons. Invalid and
divide-by-zero are absent on the finite path. Overflow always raises inexact. -/
def binaryStatus (fmt : BinaryInterchange.FloatFormat) (mode : RoundingMode)
    (negative : Bool) (magnitude : ℚ) (rounded : BinaryInterchange.Model fmt) :
    Numerics.IEEEStatus :=
  let overflow := binaryOverflow fmt mode negative magnitude
  let exact := if negative then -magnitude else magnitude
  let inexact := overflow || decide (BinaryInterchange.Model.toRat? rounded ≠ some exact)
  { overflow
    inexact
    underflow := !overflow && binaryTiny fmt mode negative magnitude rounded && inexact }

/-- Ternary value of a binary conversion: the delivered value compared with the exact signed
rational, read through `toRat?` like the inexact flag of `binaryStatus`. A non-finite delivery is
an overflow and compares by the sign of the exact value. -/
def binaryTernary (fmt : BinaryInterchange.FloatFormat) (negative : Bool) (magnitude : ℚ)
    (rounded : BinaryInterchange.Model fmt) : Ordering :=
  let exact := if negative then -magnitude else magnitude
  match BinaryInterchange.Model.toRat? rounded with
  | some delivered => compare delivered exact
  | none => if negative then .lt else .gt

/-- Convert a decimal datum to an IEEE binary destination in any of the five rounding
directions. The IEEE descriptor proof excludes finite-only exceptional-value policies.
A finite input's coefficient and quantum exponent are evaluated as an exact rational, so the
source decimal cohort does not affect the binary result. The ternary value compares the
delivered value with the exact decimal value, and infinities and NaNs have `.eq`. -/
def toBinary (target : BinaryInterchange.FloatFormat) (_hIEEE : target.isIEEE = true)
    (mode : RoundingMode) (x : Datum) : BinaryInterchange.Model.IEEEOutcome target :=
  match x with
  | .finite negative coefficient quantum =>
      let magnitude := (coefficient : ℚ) * (10 : ℚ) ^ quantum
      let rounded := roundBinaryMagnitude target mode negative magnitude
      { value := rounded
        status := binaryStatus target mode negative magnitude rounded
        ternary := binaryTernary target negative magnitude rounded }
  | .infinity negative =>
      -- An IEEE destination keeps the exact infinity.
      { value := BinaryInterchange.Model.infinityOrMaxFinite target negative
        status := {}
        ternary := .eq }
  | .nan negative signaling payload =>
      { value := binaryNaN target negative payload
        status := { invalid := signaling }
        ternary := .eq }

end FloatLib.Floats.Formats.DecimalInterchange.Conversion
