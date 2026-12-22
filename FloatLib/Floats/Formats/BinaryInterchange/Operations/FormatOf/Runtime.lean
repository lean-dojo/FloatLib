/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Reduction.ScaledProduct.Runtime

/-!
# Arithmetic with operands and result in different formats

IEEE 754-2019 §5.4.1 specifies its arithmetic operations as formatOf operations: the operands
may have any formats of the radix, and the result is computed as if with unbounded range and
precision and rounded once into the destination format, which need not be a format of an
operand. ISO/IEC 9899:2024 (C23, N3220) F.3 paragraph 2 states the requirement for C, where
`(long double) f * d` multiplies a `float` and a `double` into a `long double`.

`formatOfAddition`, `formatOfSubtraction`, `formatOfMultiplication`, `formatOfDivision` and
`formatOfFusedMultiplyAdd` are these operations for every destination `FloatFormat` and every
operand format, in every rounding direction, with the flags and the ternary value of the one
rounding. `Model.add`, `sub`, `mul`, `div` and `fma` are the case of one format. A sum of two
`binary64` values rounded into `binary32` this way has no double rounding, unlike `cast` after
`add`.

Each operand is read as an exact value (`Reduction.Internal.Factor.ofValue`): a dyadic, an
infinity, or a NaN quieted and carried into the destination format by `cast`, with its sign and,
where it fits, its payload. `formatOfSubtraction` adds the exact negation of `y`
(`Reduction.Internal.Factor.ofNeg`). The special cases are those of the operations of one format:

* a NaN operand (for `formatOfSubtraction`, the negated `y`) gives that NaN, a signaling one
  before a quiet one and the left operand before the right, with `invalid` for a signaling NaN;
* infinities of opposite signs added, zero times infinity, zero divided by zero and infinity
  divided by infinity raise `invalid` and give the default NaN of the destination;
* a nonzero finite value divided by zero gives the infinity of the sign of the quotient and
  raises `divideByZero`;
* an exact zero sum has the sign that the rounding direction prescribes: negative when both
  terms are negative, and when they differ and the direction is toward negative infinity. The
  zero of a format with one zero is a positive zero, and its exact negation a negative one.

The destination need not have infinities or NaNs, and its special results then carry the flags
of `cast` with `status := true`. An exact infinity is the overflow result of its sign
(`nativeOverflow`). In a destination without infinities that is its NaN of that sign (the one
NaN of a format with one zero), or its largest finite value of that sign when it has no NaN
either, and an infinite operand raises `overflow` and `inexact` there, while a division by zero
raises `divideByZero` alone, as `Model.div` does in such a format. In a destination without NaNs
a NaN operand and the default NaN of an invalid operation are `+0`, with `invalid`.

Compiled code adds the two finite terms of an addition, a subtraction or a fused multiply-add with
`addDyadicForRounding` at the precision of the destination (`formatOfAddition_eq_internal`,
`formatOfSubtraction_eq_internal`, `formatOfFusedMultiplyAdd_eq_internal`), so operands far apart
in exponent build no integer as wide as their exponent gap. The bounded sum rounds and raises the
same flags as the exact one (`Factor.deliver_addDyadicForRounding`).

`formatOfSquareRoot` is in `Operations.FormatOf.SquareRoot`. `ExecDType.convertFromInt` is the
formatOf conversion from an integer.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

namespace Reduction.Internal

/--
The exact product of two factors: a signaling NaN before a quiet one and the left before the
right, zero times infinity invalid, and a zero product with the product of the signs.
-/
def Factor.mul {destination : FloatFormat} : Factor destination → Factor destination →
    Factor destination
  | .invalid, _ | _, .invalid => .invalid
  | .nan left true, _ => .nan left true
  | .nan left false, .nan right signaling => if signaling then .nan right true else .nan left false
  | .nan left false, _ => .nan left false
  | _, .nan right signaling => .nan right signaling
  | .infinity left, .infinity right => .infinity (Bool.xor left right)
  | .infinity negative, .finite value | .finite value, .infinity negative =>
      if value.significand == 0 then .invalid else .infinity (Bool.xor negative value.negative)
  | .finite left, .finite right =>
      .finite
        { negative := Bool.xor left.negative right.negative
          significand := left.significand * right.significand
          exponent := left.exponent + right.exponent }

/--
The outcome of an exact result in the destination format: a finite nonzero value rounded once
in `mode`, an exact zero with the sign `zeroNegative`, the default NaN with `invalid`, and the
flags of `cast` for the rest. A NaN raises `invalid` when it was signaling or when the
destination has no NaN, where it is `+0`. An infinity is the overflow result of its sign
(`nativeOverflow`), with `overflow` and `inexact` when that is not an infinity.
-/
def Factor.deliver {destination : FloatFormat} (factor : Factor destination)
    (mode : IEEERoundingMode) (zeroNegative : Bool) : IEEEOutcome destination :=
  match factor with
  | .invalid => outcomeWithInvalid (invalidResult destination) true
  | .nan value signaling => outcomeWithInvalid value (signaling || !isNaN value)
  | .infinity negative =>
      let value := nativeOverflow destination negative
      { value
        status := if isInfinite value then .clear else { overflow := true, inexact := true }
        ternary := exactInfinityTernary negative value }
  | .finite exact =>
      if exact.significand == 0 then
        { value := zero destination zeroNegative, status := .clear, ternary := .eq }
      else
        Model.dyadicRoundingOutcome destination mode exact
          (Internal.Directed.roundDyadic destination mode exact)

/--
The outcome of an exact sum cannot tell `addDyadicForRounding (destination.fracWidth + 3)` from the
sum: the two are zero together, and they round and classify alike
(`Internal.Directed.roundDyadic_addDyadicForRounding`,
`dyadicRoundingOutcome_addDyadicForRounding`).
-/
theorem Factor.deliver_addDyadicForRounding {destination : FloatFormat}
    (left right : Numerics.Dyadic) (mode : IEEERoundingMode) (zeroNegative : Bool) :
    (Factor.finite (addDyadicForRounding (destination.fracWidth + 3) left right) :
        Factor destination).deliver mode zeroNegative =
      (Factor.finite (addDyadic left right) : Factor destination).deliver mode zeroNegative := by
  simp only [Factor.deliver, beq_iff_eq,
    addDyadicForRounding_significand_eq_zero_iff (destination.fracWidth + 3) (by omega),
    Internal.Directed.roundDyadic_addDyadicForRounding,
    dyadicRoundingOutcome_addDyadicForRounding]

end Reduction.Internal

open Reduction.Internal (Factor)

/--
IEEE 754-2019 §5.4.1 formatOf-addition: the exact sum of two operands of any formats, rounded
once into `destination` in `mode` (nearest-even by default), with the flags and the ternary value
of that rounding. See the module documentation for the special cases.
-/
def formatOfAddition (destination : FloatFormat) {left right : FloatFormat} (x : Model left)
    (y : Model right) (mode : IEEERoundingMode := .nearest) : IEEEOutcome destination :=
  (Factor.add (Factor.ofValue x) (Factor.ofValue y)).deliver mode
    (mode.zeroSumSign (signBit x) (signBit y))

/--
`formatOfAddition` as compiled code runs it: two finite operands are summed with
`addDyadicForRounding` at the precision of `destination`, so operands far apart in exponent build no
integer as wide as their exponent gap. Other operands take `formatOfAddition`.
-/
@[inline] def Internal.formatOfAddition (destination : FloatFormat) {left right : FloatFormat}
    (x : Model left) (y : Model right) (mode : IEEERoundingMode) : IEEEOutcome destination :=
  match (Factor.ofValue x : Factor destination), (Factor.ofValue y : Factor destination) with
  | .finite dx, .finite dy =>
      (Factor.finite (addDyadicForRounding (destination.fracWidth + 3) dx dy) :
          Factor destination).deliver mode (mode.zeroSumSign (Model.signBit x) (Model.signBit y))
  | _, _ => Model.formatOfAddition destination x y mode

/-- Compiled formatOf addition rounds and classifies the bounded sum, as the exact one. -/
@[csimp] theorem formatOfAddition_eq_internal :
    @formatOfAddition = @Internal.formatOfAddition := by
  funext destination left right x y mode
  unfold Internal.formatOfAddition
  split
  · rename_i dx dy hx hy
    rw [Factor.deliver_addDyadicForRounding]
    simp only [formatOfAddition, hx, hy, Factor.add]
  · rfl

/--
IEEE 754-2019 §5.4.1 formatOf-subtraction: the exact sum of `x` and the exact negation of `y`,
rounded as `formatOfAddition` rounds a sum. The negation is that of the exact value, so the zero
of a format with one zero is subtracted as a positive zero; a NaN `y` is negated by `neg`.
-/
def formatOfSubtraction (destination : FloatFormat) {left right : FloatFormat} (x : Model left)
    (y : Model right) (mode : IEEERoundingMode := .nearest) : IEEEOutcome destination :=
  (Factor.add (Factor.ofValue x) (Factor.ofNeg y)).deliver mode
    (mode.zeroSumSign (signBit x) (!signBit y))

/--
`formatOfSubtraction` as compiled code runs it: a finite `x` and the exact negation of a finite `y`
are summed with `addDyadicForRounding` at the precision of `destination`, so operands far apart in
exponent build no integer as wide as their exponent gap. Other operands take `formatOfSubtraction`.
-/
@[inline] def Internal.formatOfSubtraction (destination : FloatFormat) {left right : FloatFormat}
    (x : Model left) (y : Model right) (mode : IEEERoundingMode) : IEEEOutcome destination :=
  match (Factor.ofValue x : Factor destination), (Factor.ofNeg y : Factor destination) with
  | .finite dx, .finite dy =>
      (Factor.finite (addDyadicForRounding (destination.fracWidth + 3) dx dy) :
          Factor destination).deliver mode
        (mode.zeroSumSign (Model.signBit x) (!Model.signBit y))
  | _, _ => Model.formatOfSubtraction destination x y mode

/-- Compiled formatOf subtraction rounds and classifies the bounded sum, as the exact one. -/
@[csimp] theorem formatOfSubtraction_eq_internal :
    @formatOfSubtraction = @Internal.formatOfSubtraction := by
  funext destination left right x y mode
  unfold Internal.formatOfSubtraction
  split
  · rename_i dx dy hx hy
    rw [Factor.deliver_addDyadicForRounding]
    simp only [formatOfSubtraction, hx, hy, Factor.add]
  · rfl

/--
IEEE 754-2019 §5.4.1 formatOf-multiplication: the exact product of two operands of any formats,
rounded once into `destination` in `mode` (nearest-even by default), with the flags and the
ternary value of that rounding. See the module documentation for the special cases.
-/
def formatOfMultiplication (destination : FloatFormat) {left right : FloatFormat}
    (x : Model left) (y : Model right) (mode : IEEERoundingMode := .nearest) :
    IEEEOutcome destination :=
  (Factor.mul (Factor.ofValue x) (Factor.ofValue y)).deliver mode
    (Bool.xor (signBit x) (signBit y))

/--
IEEE 754-2019 §5.4.1 formatOf-fusedMultiplyAdd: the exact value of `x * y + z` for operands of
any formats, rounded once into `destination` in `mode` (nearest-even by default). Zero times
infinity raises `invalid` whatever the addend is, and delivers the addend when it is a NaN, as
`Model.fma` does (IEEE 754-2019 §7.2 leaves the flag to the implementation when the addend is a
quiet NaN).
-/
def formatOfFusedMultiplyAdd (destination : FloatFormat) {left right addend : FloatFormat}
    (x : Model left) (y : Model right) (z : Model addend)
    (mode : IEEERoundingMode := .nearest) : IEEEOutcome destination :=
  match Factor.mul (Factor.ofValue x) (Factor.ofValue y), (Factor.ofValue z : Factor
    destination) with
  | .invalid, .nan value _ => outcomeWithInvalid value true
  | product, term =>
      (Factor.add product term).deliver mode
        (mode.zeroSumSign (Bool.xor (signBit x) (signBit y)) (signBit z))

/--
`formatOfFusedMultiplyAdd` as compiled code runs it: a finite exact product and a finite addend are
summed with `addDyadicForRounding` at the precision of `destination`, so an addend far from the
product in exponent builds no integer as wide as their gap. Other operands take
`formatOfFusedMultiplyAdd`.
-/
@[inline] def Internal.formatOfFusedMultiplyAdd (destination : FloatFormat)
    {left right addend : FloatFormat} (x : Model left) (y : Model right) (z : Model addend)
    (mode : IEEERoundingMode) : IEEEOutcome destination :=
  match (Factor.mul (Factor.ofValue x) (Factor.ofValue y) : Factor destination),
      (Factor.ofValue z : Factor destination) with
  | .finite product, .finite term =>
      (Factor.finite (addDyadicForRounding (destination.fracWidth + 3) product term) :
          Factor destination).deliver mode
        (mode.zeroSumSign (Bool.xor (Model.signBit x) (Model.signBit y)) (Model.signBit z))
  | _, _ => Model.formatOfFusedMultiplyAdd destination x y z mode

/-- Compiled formatOf FMA rounds and classifies the bounded sum, as the exact one. -/
@[csimp] theorem formatOfFusedMultiplyAdd_eq_internal :
    @formatOfFusedMultiplyAdd = @Internal.formatOfFusedMultiplyAdd := by
  funext destination left right addend x y z mode
  unfold Internal.formatOfFusedMultiplyAdd
  split
  · rename_i product term hproduct hterm
    rw [Factor.deliver_addDyadicForRounding]
    simp only [formatOfFusedMultiplyAdd, hproduct, hterm, Factor.add]
  · rfl

/--
IEEE 754-2019 §5.4.1 formatOf-division: the exact quotient of two operands of any formats,
rounded once into `destination` in `mode` (nearest-even by default), with the flags and the
ternary value of that rounding. A nonzero finite dividend over zero gives the infinity of the
sign of the quotient as the destination encodes it (`nativeOverflow`: in a destination without
infinities the NaN of that sign, the one NaN of a format with one zero, or the largest finite
value of that sign when there is no NaN either) and raises `divideByZero`. See the module
documentation for the other special cases.
-/
def formatOfDivision (destination : FloatFormat) {left right : FloatFormat} (x : Model left)
    (y : Model right) (mode : IEEERoundingMode := .nearest) : IEEEOutcome destination :=
  let sign := Bool.xor (signBit x) (signBit y)
  match (Factor.ofValue x : Factor destination), (Factor.ofValue y : Factor destination) with
  | .finite dx, .finite dy =>
      if dy.significand == 0 then
        if dx.significand == 0 then
          outcomeWithInvalid (invalidResult destination) true
        else
          { value := nativeOverflow destination sign, status := { divideByZero := true }
            ternary := exactInfinityTernary sign (nativeOverflow destination sign) }
      else if dx.significand == 0 then
        { value := zero destination sign, status := .clear, ternary := .eq }
      else
        Model.rationalRoundingOutcomeScaled destination mode sign dx.significand dy.significand
          (dx.exponent - dy.exponent)
          (Internal.Directed.roundRatScaled destination mode sign dx.significand dy.significand
            (dx.exponent - dy.exponent))
  | .infinity _, .infinity _ => Factor.invalid.deliver mode sign
  | .infinity _, .finite _ => (Factor.infinity sign).deliver mode sign
  | .finite _, .infinity _ =>
      { value := zero destination sign, status := .clear, ternary := .eq }
  | dividend, divisor => (Factor.add dividend divisor).deliver mode sign

end Model
end FloatLib.Floats.Formats.BinaryInterchange
