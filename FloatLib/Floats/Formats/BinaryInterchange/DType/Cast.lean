/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Executable.Conversion.Core
public import FloatLib.Floats.Formats.BinaryInterchange.Operations.Runtime
public import FloatLib.Numerics.Representations.FixedInt.Semantics.Basic
public meta import FloatLib.Tactic.IEEENames

/-!
# Executable scalar conversions

Integer-to-float conversion rounds once in a given IEEE direction and reports the resulting IEEE
status. Float-to-integer conversion first rounds to an unbounded mathematical integer, then checks
that integer against the signed destination range. A value whose exponent alone puts it out of
range is rejected before that integer is formed, so the cost does not grow with the exponent.
NaN, infinity, and an out-of-range integer are failures, so no branch silently substitutes zero or
wraps modulo the width.

`DType.Semantics` relates this executable policy to integer and real arithmetic.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace ExecDType

open FloatLib.Numerics
open FloatLib.Numerics.Representations
open FixedInt Model

/--
Convert a fixed-width signed integer to `fmt` with IEEE status and ternary value, the kernel of
`ExecDType.convertFromInt fmt x (mode := mode) (status := true)`.

The integer is decoded to an exact dyadic before one destination rounding, and the ternary value
compares the delivered value with that integer.
-/
@[inline] def Internal.Status.convertFromInt {width : Nat} (fmt : FloatFormat)
    (x : FixedInt width) (mode : IEEERoundingMode) : IEEEOutcome fmt :=
  let n := toInt x
  let exact : Numerics.Dyadic :=
    { negative := decide (n < 0)
      significand := n.natAbs
      exponent := 0 }
  let rounded := Model.Internal.Directed.roundDyadic fmt mode exact
  dyadicRoundingOutcome fmt mode exact rounded

/--
Convert a fixed-width signed integer to `fmt`, rounding once in `mode` (nearest-even by default).
With `status := true` the result is the `IEEEOutcome` carrying the exception flags and the ternary
value.

The integer is decoded to an exact dyadic before the one destination rounding. This works for
every source width and every binary-interchange destination format.
-/
@[macro_inline] def convertFromInt {width : Nat} (fmt : FloatFormat)
    (x : FixedInt width) (mode : IEEERoundingMode := .nearest) (status : Bool := false) :
    match status with
    | true => IEEEOutcome fmt
    | false => Model fmt :=
  match status with
  | true => Internal.Status.convertFromInt fmt x mode
  | false => (Internal.Status.convertFromInt fmt x mode).value

/--
A nonzero dyadic whose exponent exceeds `width` rounds, in every direction, to an integer of
magnitude at least `2 ^ (width + 1)` with the sign of the dyadic: below the signed range of
`width` bits when the dyadic is negative, and above it otherwise.
-/
theorem roundDyadicToInt_beyond_of_lt_exponent {width : Nat} (mode : IEEERoundingMode)
    {exact : Numerics.Dyadic} (hsignificand : exact.significand ≠ 0)
    (hexponent : (width : Int) < exact.exponent) :
    if exact.negative then Model.roundDyadicToInt mode exact < FixedInt.minValue width
    else FixedInt.maxValue width < Model.roundDyadicToInt mode exact := by
  obtain ⟨negative, significand, exponent⟩ := exact
  dsimp only at hsignificand hexponent ⊢
  obtain ⟨shift, rfl⟩ : ∃ shift : Nat, exponent = shift := ⟨exponent.toNat, by omega⟩
  have hshift : width < shift := by exact_mod_cast hexponent
  have hlarge : (2 : Int) ^ (width + 1) ≤ ((significand <<< shift : Nat) : Int) := by
    rw [Nat.shiftLeft_eq]
    push_cast
    calc (2 : Int) ^ (width + 1) ≤ 2 ^ shift := pow_le_pow_right₀ (by norm_num) hshift
      _ ≤ significand * 2 ^ shift := by
        have : (1 : Int) ≤ significand := by exact_mod_cast Nat.pos_of_ne_zero hsignificand
        nlinarith [pow_pos (show (0 : Int) < 2 by norm_num) shift]
  have hpow : (2 : Int) ^ (width - 1) < 2 ^ (width + 1) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  unfold Model.roundDyadicToInt
  simp only [beq_iff_eq, hsignificand, ite_false]
  cases negative
  · simp only [Bool.false_eq_true, ite_false]
    rw [FixedInt.maxValue_eq]
    change _ < ((significand <<< shift : Nat) : Int)
    omega
  · simp only [ite_true]
    change -((significand <<< shift : Nat) : Int) < FixedInt.minValue width
    rcases Nat.eq_zero_or_pos width with rfl | hwidth
    · have hmin : FixedInt.minValue 0 = 0 := rfl
      rw [hmin]
      have : (0 : Int) < 2 ^ (0 + 1) := by norm_num
      omega
    · rw [FixedInt.minValue_eq hwidth]
      omega

/--
A nonzero dyadic whose exponent exceeds `width` rounds, in every direction, outside the signed
range of `width` bits (`roundDyadicToInt_beyond_of_lt_exponent`).
-/
theorem not_inRange_roundDyadicToInt_of_lt_exponent {width : Nat} (mode : IEEERoundingMode)
    {exact : Numerics.Dyadic} (hsignificand : exact.significand ≠ 0)
    (hexponent : (width : Int) < exact.exponent) :
    ¬FixedInt.InRange width (Model.roundDyadicToInt mode exact) := by
  have hbeyond := roundDyadicToInt_beyond_of_lt_exponent (width := width) mode hsignificand
    hexponent
  intro ⟨hlow, hhigh⟩
  split at hbeyond <;> omega

/--
Convert a binary-interchange value to a checked signed integer, rounding in direction `mode`.

A finite source is first rounded to an unbounded `Int`. The conversion succeeds only when that
integer fits in `width` signed bits. A nonzero source whose exponent exceeds `width` is out of
range in every direction (`not_inRange_roundDyadicToInt_of_lt_exponent`), and fails before its
integer is formed. The status reports whether rounding discarded a fractional part. Infinity and
NaN fail with their source classification. NaN failures preserve the sign, signaling class, and
diagnostic payload without the quiet bit.
-/
@[inline] def convertToIntegerExact {width : Nat} {fmt : FloatFormat} (x : Model fmt)
    (mode : IEEERoundingMode) :
    FloatLib.Floats.ExecFloat.ConversionOutcome (FixedInt width) :=
  match exactValue x with
  | .finite exact =>
      if exact.significand ≠ 0 ∧ (width : Int) < exact.exponent then
        .failure .outOfRange
      else
        let coefficient := Model.roundDyadicToInt mode exact
        if FixedInt.InRange width coefficient then
          .success (ofInt coefficient) { inexact := !Model.dyadicIsIntegral exact }
        else
          .failure .outOfRange
  | .infinity negative =>
      .failure (.infinity .source negative)
  | .nan negative signaling payload =>
      .failure (.exceptional .source
        (.nan (some (Model.payloadOfNaNField signaling payload fmt.encoding)) negative signaling))

/--
Convert a binary-interchange value to a checked signed integer, rounding in direction `mode`,
without the inexact signal: the operations `convertToInteger...` of IEEE 754-2019 §5.4.1. The
integer and the failures are those of `convertToIntegerExact`.
-/
@[inline] def convertToInteger {width : Nat} {fmt : FloatFormat} (x : Model fmt)
    (mode : IEEERoundingMode) :
    FloatLib.Floats.ExecFloat.ConversionOutcome (FixedInt width) :=
  match convertToIntegerExact x mode with
  | .success value status => .success value { status with inexact := false }
  | .failure reason => .failure reason

ieee_by_direction "IEEE 754-2019 §5.4.1" convertToInteger {width : Nat} {fmt : FloatFormat}
    (x : Model fmt) : FloatLib.Floats.ExecFloat.ConversionOutcome (FixedInt width) :=
  fun mode => convertToInteger x mode

ieee_by_direction "IEEE 754-2019 §5.4.1" convertToIntegerExact {width : Nat} {fmt : FloatFormat}
    (x : Model fmt) : FloatLib.Floats.ExecFloat.ConversionOutcome (FixedInt width) :=
  fun mode => convertToIntegerExact x mode

/-- Encode `true` as positive one and `false` as positive zero. -/
@[inline] def boolToFloat (fmt : FloatFormat) (b : Bool) : Model fmt :=
  if b then posOne fmt else posZero fmt

/-- Return `x` when `m` is true and positive zero otherwise. -/
@[inline] def maskFloat (fmt : FloatFormat) (m : Bool) (x : Model fmt) : Model fmt :=
  if m then x else posZero fmt

end ExecDType
end FloatLib.Floats.Formats.BinaryInterchange
