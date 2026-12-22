/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.ExecFloat.Backends.Compiled.FixedLimb.Pair.Core.Runtime
public import FloatLib.Kernels.FixedWord.CheckedSqrt.Runtime

import FloatLib.Kernels.FixedWord.CheckedSqrt.Compiler

/-!
# Two-word square-root runtime

For a positive normal input of a `SqrtEligible` layout, a two-word layout whose fraction has at
most 124 bits and whose bias exceeds the fraction width, `CheckedSquareRoot.rootAndRemainder`
computes the floor square root and remainder. It equals the proved restoring loop. Correctness
proofs live in `Sqrt.Proof`.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model.NativePair

open FloatLib.Numerics.FixedWord.RestoringSquareRoot

/--
The layouts the two-word square root serves: two-word layouts (`Eligible`) whose fraction has at
most 124 bits and whose bias exceeds the fraction width. A wider fraction is outside the proved
bound on the two-word remainder state, and a bias of at most the fraction width is outside the
hypotheses of the exponent lemmas in `SqrtArithmetic`. On every other layout `sqrtNormal?` and
`sqrtNormalWords?` decline every operand, so the dispatcher and the planner take this route only
here.
-/
def SqrtEligible (fmt : FloatFormat) : Prop :=
  Eligible fmt ∧ fmt.fracWidth + 1 ≤ fmt.bias ∧ fmt.fracWidth ≤ 124

/--
Decide `SqrtEligible` from the descriptor fields.

Written as an inline `if`, as for `Eligible`, the decision simplifies at closed-format call sites.
-/
@[inline] instance (fmt : FloatFormat) : Decidable (SqrtEligible fmt) :=
  if h : (fmt.isIEEE = true ∧ 64 < fmt.fracWidth ∧ fmt.bitWidth ≤ 128) ∧
      fmt.fracWidth + 1 ≤ fmt.bias ∧ fmt.fracWidth ≤ 124 then isTrue h else isFalse h

/-- Shift a normal significand by `shift` bits into four words. -/
@[inline] def alignSqrtRadicand
    (mantissa : FloatLib.Numerics.FixedWord.UInt128)
    (shift : Nat) : FloatLib.Numerics.FixedWord.UInt256 :=
  FloatLib.Numerics.FixedWord.UInt256.ofUInt128ShiftedLeft mantissa shift

/--
Try the fixed-word square root for one positive normal value.

The radicand is the significand shifted by `fracWidth` or `fracWidth + 1` bits, whichever makes the
result exponent integral, and the root is extracted with `fracWidth + 1` base-four digits. The
kernel declines every operand of a layout that is not `SqrtEligible`, and negative, zero,
subnormal, infinite and NaN operands; the dispatcher handles them. Descriptor specialization
follows the pattern described in `Dispatch.Add.Runtime`.
-/
@[specialize fmt] def sqrtNormal? {fmt : FloatFormat} (x : Model fmt) : Option (Model fmt) :=
  if x.bits.msb then
    none
  else if ¬SqrtEligible fmt then
    none
  else
    let words := toWords x
    let exponent := expField fmt words.hi
    if exponent == 0 || exponent == expAllOnes fmt then
      none
    else
      let mantissa := normalMantissa fmt (fracHigh fmt words.hi) words.lo
      let shift := if (exponent &&& 1) == 1 then fmt.fracWidth else fmt.fracWidth + 1
      let radicand := alignSqrtRadicand mantissa shift
      let state :=
        FloatLib.Numerics.FixedWord.CheckedSquareRoot.rootAndRemainder radicand
          (fmt.fracWidth + 1)
      let rounded := roundRoot state
      let carry := isCarry fmt rounded
      let resultExponent :=
        (exponent + UInt64.ofNat fmt.bias) / 2 + if carry then 1 else 0
      some <| packNormal fmt false resultExponent (normalizeCarry fmt carry rounded)

/--
`sqrtNormal?` on the storage words of the operand, returning the storage words of an accepted
root. Two-word carriers call this form, and `Sqrt.Proof.sqrtNormal?_of_words` relates the two.
-/
@[inline] def sqrtNormalWords? (fmt : FloatFormat) (words : FloatLib.Numerics.FixedWord.UInt128) :
    Option FloatLib.Numerics.FixedWord.UInt128 :=
  if signBit fmt words.hi then
    none
  else if ¬SqrtEligible fmt then
    none
  else
    let exponent := expField fmt words.hi
    if exponent == 0 || exponent == expAllOnes fmt then
      none
    else
      let mantissa := normalMantissa fmt (fracHigh fmt words.hi) words.lo
      let shift := if (exponent &&& 1) == 1 then fmt.fracWidth else fmt.fracWidth + 1
      let radicand := alignSqrtRadicand mantissa shift
      let state :=
        FloatLib.Numerics.FixedWord.CheckedSquareRoot.rootAndRemainder radicand
          (fmt.fracWidth + 1)
      let rounded := roundRoot state
      let carry := isCarry fmt rounded
      let resultExponent :=
        (exponent + UInt64.ofNat fmt.bias) / 2 + if carry then 1 else 0
      some <| packNormalWords fmt false resultExponent (normalizeCarry fmt carry rounded)

end FloatLib.Floats.Formats.BinaryInterchange.Model.NativePair
