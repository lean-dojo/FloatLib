/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.ExecFloat.Backends.Compiled.Word.Full.Subtraction.Runtime

/-!
# Native binary64 addition and subtraction runtime

The binary64 dispatcher tries shared one-word addition first. After a decline it decodes finite
components; subtraction can first recover an exact difference with the signed Sterbenz kernel.
The equal-exponent adder is available separately, not as a dispatcher retry.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model.NativeBinary64

/--
Try native same-sign addition of normal binary64 operands with the same exponent.

The sum of two 53-bit significands is rounded once to nearest-even and packed. Different signs
or exponents, a zero or exceptional exponent, or a result exponent of `0x7ff` return `none`.
-/
@[inline] def addNormalSameExponent? (x y : Value) : Option Value :=
  let xBits := toUInt64 x
  let yBits := toUInt64 y
  let xExponent := expField xBits
  let yExponent := expField yBits
  let xSign := signBit xBits
  let ySign := signBit yBits
  if xSign != ySign || xExponent == 0 || xExponent == 0x7ff ||
      yExponent != xExponent then
    none
  else
    let xMantissa := finiteMantissa xExponent (fracField xBits)
    let yMantissa := finiteMantissa yExponent (fracField yBits)
    let rounded :=
      FloatLib.Numerics.FixedWord.roundShiftRightEven (xMantissa + yMantissa) 1
    let resultExponent := xExponent + 1
    if 0x7ff ≤ resultExponent then
      none
    else
      some <| ofUInt64 <|
        packFieldsWord xSign resultExponent
          (rounded - 0x0010000000000000)

/-- Binary64 finite addition is the component kernel `addFiniteComponents?`. -/
@[inline] def addFinite? (x y : Value) : Option Value :=
  addFiniteComponents? x y

/--
Try signed Sterbenz subtraction before decoding finite components for exact addition with
the negated right operand.
-/
@[inline] def subFinite? (x y : Value) : Option Value :=
  match subSignedSterbenz? x y with
  | some difference => some difference
  | none => addFinite? x (negate y)

end FloatLib.Floats.Formats.BinaryInterchange.Model.NativeBinary64
