/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.Posit.Rounding.Comparison.Runtime
public import FloatLib.Floats.Formats.Posit.Semantics.Exact.Runtime
public import FloatLib.Numerics.Exact.RationalPower.Runtime

/-!
# Once-rounded powers with rational exponents

To round a power with a rational exponent `n / d`, `RationalPower.compare` places it against the
rational posit boundaries. When `base ^ n` and `boundary ^ d` are both short, at most 65,536 bits
by `RationalPower.powerBits`, it forms and compares them, so a square root squares each boundary.
Beyond that bound no boundary is raised to a power: equality with a boundary is decided exactly,
from the exact-root classification of the power and capped exponentiation, and every other
boundary is separated by enclosures of the logarithm difference: first on binary grids of doubling
precision, whose series do not grow with the length of the base or the boundary; then, for a
rational power short enough to form, by one enclosure from that exact power; and then by exact
enclosures of increasing degree. Capped exponentiation alone raises the base's root to the
exponent's numerator, and it stops once a partial power exceeds the boundary's numerator or
denominator, so large exponent numerators and denominators create no large integers.

Some cases take a shorter path. A negative base with an integral exponent uses the same magnitude
comparison and takes its sign from the exponent's parity. Integer exponents of magnitude at most
the posit width use exact rational exponentiation, so simple integer powers don't pay for
logarithm intervals. For the minus-one exponentials we compare the power with `candidate + 1`,
which fuses the subtraction, so the power is never rounded to a posit first, even when the result
is very close to zero.

NaR propagates, and zero to a nonpositive exponent produces NaR. A negative base needs an integral
exponent, because every other dyadic exponent gives a nonreal power. Finite posit exponents are
dyadic, so this condition covers the real domain for negative posit bases.

## References

* Posit Working Group, *Standard for Posit Arithmetic (2022)*, March 2, 2022,
  Sections 4.1, 5.1, 5.5 and 5.6 (including footnote 10),
  <https://posithub.org/docs/posit_standard-2.pdf>.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.Posit.Model

/--
Round a positive-base rational power using exact comparisons with rational boundaries.
The real semantics require `0 < base`. Small integer exponents are evaluated exactly, and other
exponents use the exact rational-power comparator.
-/
@[noinline] def roundPositiveRatPower (format : Format) (base exponent : Rat) : Model format :=
  if exponent.den = 1 ∧ exponent.num.natAbs ≤ format.bits then
    roundRat format (base ^ exponent.num)
  else
    ComparisonRounding.round format (FloatLib.Numerics.RationalPower.compare base exponent)

/--
Round an exact rational power once. Negative bases require integral exponents, and zero
requires a positive exponent. A negative base rounds its magnitude and restores the sign.
-/
@[noinline] def roundRatPower (format : Format) (base exponent : Rat) : Model format :=
  if base = 0 then
    if 0 < exponent then zero format else nar format
  else if base = 1 then
    roundRat format 1
  else if base < 0 then
    if exponent.den = 1 then
      let magnitude := roundPositiveRatPower format (-base) exponent
      if exponent.num % 2 = 0 then magnitude else negate magnitude
    else nar format
  else
    roundPositiveRatPower format base exponent

/--
General posit power with one final rounding and standard NaR propagation. Boundary comparisons
are exact.
-/
@[inline] def pow {format : Format} (base exponent : Model format) : Model format :=
  match base.toRat?, exponent.toRat? with
  | some b, some e => roundRatPower format b e
  | _, _ => nar format

/-- Base-two exponential, rounded once using exact rational-power comparisons. -/
@[inline] def exp2 {format : Format} (value : Model format) : Model format :=
  match value.toRat? with
  | some e => roundRatPower format 2 e
  | none => nar format

/-- Base-ten exponential, rounded once using exact rational-power comparisons. -/
@[inline] def exp10 {format : Format} (value : Model format) : Model format :=
  match value.toRat? with
  | some e => roundRatPower format 10 e
  | none => nar format

/--
Round a positive-base power minus one with a single signed rounding.
The real semantics require `0 < base`. Shifting the candidates by one keeps the cancellation
exact.
Small integer exponents use exact rational exponentiation and subtraction before rounding.
-/
@[noinline] def roundRatPowerMinusOne (format : Format) (base exponent : Rat) : Model format :=
  if exponent.den = 1 ∧ exponent.num.natAbs ≤ format.bits then
    roundRat format (base ^ exponent.num - 1)
  else
    ComparisonRounding.roundSigned format
      (fun candidate => FloatLib.Numerics.RationalPower.compare base exponent (candidate + 1))

/-- Base-two exponential minus one, with fused subtraction and NaR propagation. -/
@[inline] def exp2Minus1 {format : Format} (value : Model format) : Model format :=
  match value.toRat? with
  | some e => roundRatPowerMinusOne format 2 e
  | none => nar format

/-- Base-ten exponential minus one, with fused subtraction and NaR propagation. -/
@[inline] def exp10Minus1 {format : Format} (value : Model format) : Model format :=
  match value.toRat? with
  | some e => roundRatPowerMinusOne format 10 e
  | none => nar format

end FloatLib.Floats.Formats.Posit.Model
