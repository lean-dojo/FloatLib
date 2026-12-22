/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.Posit.Algebraic.RationalPower.Runtime
public import FloatLib.Floats.Formats.Posit.Rounding.Runtime
public import FloatLib.Floats.Formats.Posit.Semantics.Exact.Runtime

/-!
# Once-rounded integer powers and compound

Integer exponentiation happens in the exact rational field, and compound forms `1 + x` exactly
too, so neither that addition nor any intermediate power is rounded to the posit format. The power
of a nonzero base is formed and rounded in two cases: when `RationalPower.short` allows it (an
exponent of at most 256, or a bound `RationalPower.powerBits` of at most `RationalPower.exactBits`),
and, through `roundPositiveRatPower`, whenever the exponent's magnitude is at most the posit width.
Any other power is never formed: `roundRatPower` places it against the posit boundaries with
`RationalPower.compare`, an exact equality test and logarithm enclosures, so an exponent such as
`2 ^ 40` costs no huge integer. Because the integer exponent is a fixed
parameter, exponent zero gives the constant one on every finite input, a zero base included. That
differs from the two-posit `pow` operation, whose two-variable limit at `(0, 0)` is not unique.
Zero to a negative power produces NaR.

## Reference

* [Posit Standard (2022), §§4.2, 5.1, 5.6 and 5.8](https://posithub.org/docs/posit_standard-2.pdf)
-/

@[expose] public section

namespace FloatLib.Floats.Formats.Posit.Model

/--
Round an exact rational integer power once. Zero to a negative power produces NaR, and this
domain check is what keeps the total field convention `0⁻¹ = 0` from defining the result.
For the fixed exponent zero, the underlying function is the constant one. A power of a nonzero base
is formed and rounded when `RationalPower.short` allows it. Otherwise `roundRatPower` rounds it:
that forms the power when the exponent's magnitude is at most `format.bits`
(`roundPositiveRatPower`), and otherwise places it against the posit boundaries with
`RationalPower.compare`, which never forms it.
-/
def roundIntPower (format : Format) (base : Rat) (exponent : Int) : Model format :=
  if base = 0 then
    if exponent < 0 then nar format else if exponent = 0 then roundRat format 1 else zero format
  else if FloatLib.Numerics.RationalPower.short base exponent.natAbs 0 then
    roundRat format (base ^ exponent)
  else roundRatPower format base exponent

/-- Fixed integer power, rounded once. NaR propagates, and zero to a negative power gives NaR. -/
@[inline] def powInt {format : Format} (value : Model format) (exponent : Int) : Model format :=
  match value.toRat? with
  | none => nar format
  | some q => roundIntPower format q exponent

/--
Compound `(1 + x) ^ n`, rounded once. NaR propagates, and `x = -1` with a negative exponent produces
NaR. Exponent zero gives one even at `x = -1`, since the integer parameter is fixed in §5.8. Both
the addition and exponentiation are exact before the final posit rounding.
-/
@[inline] def compound {format : Format} (value : Model format) (exponent : Int) : Model format :=
  match value.toRat? with
  | none => nar format
  | some q => roundIntPower format (1 + q) exponent

end FloatLib.Floats.Formats.Posit.Model
