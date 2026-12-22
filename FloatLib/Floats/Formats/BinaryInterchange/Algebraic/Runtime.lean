/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.ExecFloat.Backends.Compiled.Generic.Sqrt.Runtime
public import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.Rounding.SqrtRuntime
public import FloatLib.Floats.Formats.BinaryInterchange.Dyadic.Decode

/-!
# Single-round binary algebraic operations

Each operation here evaluates an exact expression and rounds only the final result. The norm forms
an exact dyadic sum of squares. Square roots use integer square root after exact target scaling.
Other roots take an integer root in the same way up to a degree set by the precision, and beyond it
compare the root with rational boundaries, which forms no long power, so a binary64
`rootn 2 (2^40)` takes milliseconds. Every
width and complete descriptor uses the same algorithms, and specializing on the descriptor lets
compiled calls share format constants and drop encoding branches that cannot apply. Integer
powers can materialize large exact integers, because the exponent is not capped: a binary64
`pown 2 (2^40)` stops Lean, where `Algebraic.Directed.pown` locates the same result without
forming the power.

The exact values also grow with the exponents of the operands: `hypot` adds the two squares as one
integer as wide as twice their exponent gap, and `rSqrt`, `rootn` and `pown` read the operand as an
exact rational. In a format with a wide exponent field, an operand near an end of its range takes
about one to three seconds at 30 exponent bits with a 10-bit fraction. From 34 bits `hypot`, `rSqrt`
and `rootn` stop Lean there, and `pown` takes minutes or stops it.

Signed zero, infinities and invalid arguments are handled before exact evaluation. A zero
integer exponent returns one, even for a quiet NaN base, but signaling NaNs are quieted first.
Degree zero is invalid for `rootn` at every input, a NaN included (ISO/IEC 9899:2024 F.10.4.8): a
NaN gives that NaN quieted and every other input the invalid result.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model

/-- Round an exact rational value once, using the complete format descriptor. -/
@[inline] def roundAlgebraicRat (fmt : FloatFormat) (value : Rat) : Model fmt :=
  roundRat fmt (decide (value < 0)) value.num.natAbs value.den

namespace Algebraic

/-- Square root of an exact dyadic sum of squares, with no intermediate format rounding. -/
@[inline] def hypotDyadic (fmt : FloatFormat) (left right : Numerics.Dyadic) : Model fmt :=
  let sum := left.sumSquares right
  FiniteSqrt.sqrtPositiveDyadic fmt sum.significand sum.exponent

end Algebraic

/--
Reciprocal square root, rounded once from the exact reciprocal radicand.

Positive infinity gives positive zero. Signed zero gives the correspondingly signed overflow
value. Negative nonzero inputs are invalid, and NaNs follow the unary propagation policy.
-/
@[specialize fmt] def rSqrt {fmt : FloatFormat} (value : Model fmt) : Model fmt :=
  match chooseNaN1 value with
  | some nan => nan
  | none =>
    if isZero value then nativeOverflow fmt (signBit value)
    else if signBit value then invalidResult fmt
    else if isInfinite value then posZero fmt
    else
      match toRat? value with
      | none => invalidResult fmt
      | some q => AlgebraicRounding.sqrtRat fmt false q⁻¹

/--
Euclidean norm, rounded once from the exact sum of squares.

An infinite operand gives positive overflow, including when the other operand is a quiet NaN.
A signaling NaN takes precedence. Two zeros give positive zero, independently of their signs.
-/
@[specialize fmt] def hypot {fmt : FloatFormat} (left right : Model fmt) : Model fmt :=
  if isSignaling left || isSignaling right then
    (chooseNaN2 left right).getD (invalidResult fmt)
  else if isInfinite left || isInfinite right then nativeOverflow fmt false
  else
    match chooseNaN2 left right with
    | some nan => nan
    | none =>
      match toDyadic? left, toDyadic? right with
      | some a, some b => Algebraic.hypotDyadic fmt a b
      | _, _ => invalidResult fmt

/--
Integer-exponent power with one final rounding.

For nonzero finite bases, exponentiation takes place in the exact rationals, including negative
exponents. For a zero or infinite base the result is negative if and only if the base is negative
and the exponent is odd. A signaling NaN is quieted before the zero-exponent rule, and otherwise
the zero exponent returns one.
-/
@[specialize fmt] def pown {fmt : FloatFormat} (value : Model fmt) (exponent : Int) : Model fmt :=
  if isSignaling value then (chooseNaN1 value).getD (invalidResult fmt)
  else if exponent = 0 then posOne fmt
  else
    match chooseNaN1 value with
    | some nan => nan
    | none =>
      let sign := signBit value && exponent % 2 != 0
      if isZero value then
        if exponent < 0 then nativeOverflow fmt sign else zero fmt sign
      else if isInfinite value then
        if exponent < 0 then zero fmt sign else nativeOverflow fmt sign
      else
        match toRat? value with
        | none => invalidResult fmt
        | some q => roundAlgebraicRat fmt (q ^ exponent)

/--
Integer root with one final rounding, including reciprocal roots for negative degrees.

Even degrees require a nonnegative input, while odd degrees use the signed real root.
For positive degrees, negative zero gives negative zero for odd degrees and positive zero
for even degrees. For negative degrees, either zero gives overflow, with a negative sign if and
only if the input is negative zero and the degree is odd. Negative nonzero inputs with even
degree are invalid. Degree zero is invalid for every input (ISO/IEC 9899:2024 F.10.4.8), a NaN
included: a NaN gives that NaN quieted, keeping its payload, and every other input the invalid
result `invalidResult fmt`, the values that `Algebraic.Directed.rootn` delivers with `invalid`. At
every other degree a NaN input is quieted as well, keeping its payload.
-/
@[specialize fmt] def rootn {fmt : FloatFormat} (value : Model fmt) (degree : Int) : Model fmt :=
  match chooseNaN1 value with
  | some nan => nan
  | none =>
    if degree = 0 then invalidResult fmt
    else
      let sign := signBit value && degree % 2 != 0
      if isZero value then
        if degree < 0 then nativeOverflow fmt sign else zero fmt sign
      else if signBit value && degree % 2 == 0 then invalidResult fmt
      else if isInfinite value then
        if degree < 0 then zero fmt sign else nativeOverflow fmt sign
      else
        match toRat? value with
        | none => invalidResult fmt
        | some q =>
          let radicand := if degree < 0 then |q|⁻¹ else |q|
          AlgebraicRounding.rootWithSqrt fmt sign radicand degree.natAbs

end FloatLib.Floats.Formats.BinaryInterchange.Model
