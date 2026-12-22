/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.Posit.Quire.Semantics.Runtime
public import FloatLib.Floats.Formats.Posit.Rounding.Dyadic.Runtime
public import FloatLib.Numerics.Exact.Dyadic.Arithmetic.Runtime

/-!
# Executable standard posit quire operations

These are the quire operations of Posit Standard (2022), §5.11. Every accumulation kernel works
on the signed fixed-point coefficient. A posit operand decodes to the shared exact dyadic carrier
and is shifted straight to the quire's fixed scale, so no operation ever normalizes through `Rat`.

Because the standard reserves the most negative quire word for NaR, every checked result goes
through `Model.ofCoefficient`, where NaR propagates and a signed overflow or a result equal to the
reserved word also gives quire NaR. You'll find the exact coefficient, dyadic, and rational
refinement theorems in `Arithmetic.Proof`.

## References

* Posit Working Group, *Standard for Posit Arithmetic (2022)*, March 2, 2022,
  Section 5.11, <https://posithub.org/docs/posit_standard-2.pdf>.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.Posit.Quire.Model

variable {format : Format}

/--
Add an exact dyadic increment to an ordinary quire.

Posit addition and fused product accumulation share this total integer kernel. It returns quire
NaR when the accumulator is NaR, when the increment is not an integer multiple of the quire's least
significant bit (`Aligned`), or when the exact coefficient sum isn't an ordinary quire coefficient.
Alignment depends on the value alone, not on how the increment is written: a stored exponent below
the quire scale is aligned when the significand's trailing zeros make up the difference. Decoded
ordinary posits and their exact products are always aligned.
-/
@[inline] def addDyadic
    (accumulator : Model format)
    (increment : FloatLib.Numerics.Dyadic) : Model format :=
  if accumulator.isNaR then
    nar format
  else if !isAligned format increment then
    nar format
  else
    ofCoefficient format
      (accumulator.coefficient + coefficientOfDyadic format increment)

/--
Convert a posit into the quire associated with the same descriptor, without rounding.

Every ordinary posit, zero included, is an ordinary quire coefficient at the quire scale
(`coefficientOfDyadic_ordinary`), and posit NaR becomes quire NaR.
-/
@[inline] def pToQ
    (value : FloatLib.Floats.Formats.Posit.Model format) : Model format :=
  match value.toDyadic? with
  | some dyadic =>
      ofCoefficient format (coefficientOfDyadic format dyadic)
  | none =>
      nar format

/-- Negate an ordinary quire. Quire NaR stays quire NaR. -/
@[inline] def qNegate (value : Model format) : Model format :=
  if value.isNaR then
    nar format
  else
    ofCoefficient format (-value.coefficient)

/-- Absolute value of an ordinary quire. Quire NaR stays quire NaR. -/
@[inline] def qAbs (value : Model format) : Model format :=
  if value.isNaR then
    nar format
  else if value.coefficient < 0 then
    qNegate value
  else
    value

/-- Add one posit to a quire without rounding, producing NaR on exceptional input or overflow. -/
@[inline] def qAddP
    (accumulator : Model format)
    (addend : FloatLib.Floats.Formats.Posit.Model format) : Model format :=
  match addend.toDyadic? with
  | some dyadic => addDyadic accumulator dyadic
  | none => nar format

/--
Subtract one posit from a quire without rounding, producing NaR on exceptional input or quire
overflow.
-/
@[inline] def qSubP
    (accumulator : Model format)
    (subtrahend : FloatLib.Floats.Formats.Posit.Model format) : Model format :=
  match subtrahend.toDyadic? with
  | some dyadic => addDyadic accumulator dyadic.neg
  | none => nar format

/-- Add two quires without rounding, returning quire NaR on NaR input or signed overflow. -/
@[inline] def qAddQ (left right : Model format) : Model format :=
  if left.isNaR || right.isNaR then
    nar format
  else
    ofCoefficient format (left.coefficient + right.coefficient)

/-- Subtract two quires without rounding, returning quire NaR on NaR input or signed overflow. -/
@[inline] def qSubQ (left right : Model format) : Model format :=
  if left.isNaR || right.isNaR then
    nar format
  else
    ofCoefficient format (left.coefficient - right.coefficient)

/--
Accumulate one exact posit product with no intermediate rounding.

Both posit operands must use the same `format` as the quire, enforced by the type. NaR in either
operand or in the accumulator gives quire NaR, as does a coefficient sum outside the ordinary
quire range.
-/
@[inline] def qMulAdd
    (accumulator : Model format)
    (left right : FloatLib.Floats.Formats.Posit.Model format) : Model format :=
  match left.toDyadic?, right.toDyadic? with
  | some leftValue, some rightValue =>
      addDyadic accumulator
        (FloatLib.Numerics.Dyadic.mul leftValue rightValue)
  | _, _ =>
      nar format

/--
Subtract one exact posit product from a quire with no intermediate rounding.

NaR in either operand or in the accumulator gives quire NaR, as does a coefficient difference
outside the ordinary quire range.
-/
@[inline] def qMulSub
    (accumulator : Model format)
    (left right : FloatLib.Floats.Formats.Posit.Model format) : Model format :=
  match left.toDyadic?, right.toDyadic? with
  | some leftValue, some rightValue =>
      addDyadic accumulator
        (FloatLib.Numerics.Dyadic.mul leftValue rightValue).neg
  | _, _ =>
      nar format

/--
Round a quire once to its associated posit.

The ordinary path turns the fixed-point coefficient into a shared dyadic and applies the
Posit Standard (2022) §4.1 rounder, without constructing a `Rat`: the boundary between two
neighbouring posits is the posit one bit wider that appends a one to the lower code, ties go to
the even code, and the result saturates at `maxPos` and `minPos` without underflowing a nonzero
value to zero. That boundary is the midpoint only when the appended bit is a fraction bit, so the
result need not be the nearer neighbour. Quire NaR becomes posit NaR.
-/
@[inline] def qToP (value : Model format) :
    FloatLib.Floats.Formats.Posit.Model format :=
  match value.toDyadic? with
  | some dyadic => FloatLib.Floats.Formats.Posit.Model.DyadicRounding.round format dyadic
  | none => FloatLib.Floats.Formats.Posit.Model.nar format

end FloatLib.Floats.Formats.Posit.Quire.Model
