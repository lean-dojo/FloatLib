/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Model.Fields.Optimized
public import FloatLib.Floats.Formats.BinaryInterchange.Model.Lean
public import FloatLib.Numerics.Exact.Dyadic.Comparison.Runtime
public import FloatLib.Numerics.Quantization.Deterministic -- shake: keep (public reexport)
public import FloatLib.Numerics.Kernel.Bits

/-!
# Exact dyadic decoding primitives

A finite binary interchange value decodes without loss to a sign, a natural significand, and an
integral power-of-two exponent. This module defines the IEEE-layout decoder `ieeeToDyadic?` and
the exact comparison that arithmetic, conversions, and rounding use. The descriptor-aware decoder
is `toDyadic?` (`Dyadic.Decode`), which agrees with `ieeeToDyadic?` when `fmt.isIEEE`.

Decoding depends on no arithmetic operation. So addition, multiplication, FMA, conversion, and
directed rounding share the same exact domain, and each proves its own final packing step.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Numerics

/-- Exact negation with the zero convention selected by the destination format. -/
@[inline] def negDyadic (fmt : FloatFormat) (value : Numerics.Dyadic) : Numerics.Dyadic :=
  if value.significand == 0 && !fmt.supportsSignedZero then
    Numerics.Dyadic.zero
  else
    value.neg

/-- Exact dyadic value represented by a finite value in Lean's logical float model. -/
def unpackedToDyadic? : Float.Model.UnpackedFloat → Option Numerics.Dyadic
  | .notANumber | .infinity _ => none
  | .zero sign =>
      some { negative := modelSignBit sign, significand := 0, exponent := 0 }
  | .finite sign mantissa exponent _ =>
      some
        { negative := modelSignBit sign
          significand := mantissa
          exponent }

/-- `2^k` as a `Nat`. -/
@[inline] alias pow2 := FloatLib.Numerics.Kernel.singleBit

/-- The executable shift definition of a power of two agrees with natural exponentiation. -/
theorem pow2_eq_two_pow : ∀ k : Nat, Model.pow2 k = 2 ^ k := Kernel.singleBit_eq_two_pow

/-- Natural powers of two are positive. -/
theorem pow2_pos (exponent : Nat) : 0 < pow2 exponent := by
  simp [pow2_eq_two_pow]

/--
`Numerics.Dyadic.compare` at the model boundary. Its kernel definition aligns the exponents
before comparing signed significands. In compiled code,
`Numerics.Dyadic.compareFields_eq_compareScalableFields` replaces the aligned comparison with
one that checks the leading bit positions first.
-/
def cmpDyadicAligned (a b : Numerics.Dyadic) : Ordering :=
  Numerics.Dyadic.compare a b

/--
`cmpDyadicAligned` is `Numerics.Dyadic.compare` by definition; compiled callers invoke the latter.
-/
@[csimp] theorem cmpDyadicAligned_eq_compare : @cmpDyadicAligned = @Numerics.Dyadic.compare :=
  rfl

/--
Exact comparison by `Numerics.Dyadic.Internal.compareScalable`.

Zero operands and opposite signs are decided at once. For nonzero operands of one sign, the
leading bit positions `log2 significand + exponent` decide the magnitude order unless they
coincide, and only then are the significands aligned. So the alignment shift is bounded by the
significand widths, whatever the distance between the exponents.

This lives with the decoding primitives because finite-value comparison does not depend on any
rounding operation.
-/
def cmpDyadic (a b : Numerics.Dyadic) : Ordering :=
  Numerics.Dyadic.Internal.compareScalable a b

/-- Two zero significands compare equal, independently of their signs and exponents. -/
theorem cmpDyadic_eq_eq_of_significand_eq_zero {left right : Numerics.Dyadic}
    (hleft : left.significand = 0) (hright : right.significand = 0) :
    cmpDyadic left right = .eq := by
  simp [cmpDyadic, Numerics.Dyadic.Internal.compareScalable,
    Numerics.Dyadic.Internal.compareScalableFields, hleft, hright]

/-- The leading-position comparison agrees with exponent alignment for every operand pair. -/
theorem cmpDyadic_eq_cmpDyadicAligned (a b : Numerics.Dyadic) :
    cmpDyadic a b = cmpDyadicAligned a b :=
  Numerics.Dyadic.Internal.compareScalable_eq_compare a b

/--
Exchanging the operands of the exact comparison reverses its result.

Both operands are aligned to the same smaller exponent whichever comes first, so the aligned
form reduces this to `Int.compare_swap`.
-/
theorem cmpDyadic_swap (a b : Numerics.Dyadic) : (cmpDyadic a b).swap = cmpDyadic b a := by
  rw [cmpDyadic_eq_cmpDyadicAligned, cmpDyadic_eq_cmpDyadicAligned]
  unfold cmpDyadicAligned Numerics.Dyadic.compare Numerics.Dyadic.compareFields
  have hexponent : (if b.exponent ≤ a.exponent then b.exponent else a.exponent) =
      (if a.exponent ≤ b.exponent then a.exponent else b.exponent) := by
    split <;> split <;> omega
  rw [hexponent, Bool.and_comm]
  split
  · rfl
  · exact Int.compare_swap _ _

/--
Decode an IEEE bit pattern into an exact dyadic.

- NaN / Inf → `none`
- ±0 → `mant = 0`, `exp = 0` (sign preserved)
- subnormal → `mant = frac`, `exp = ieeeMinSubnormalExponent fmt`
- normal → `mant = 2^fracWidth + frac`, `exp = e_biased - (bias + fracWidth)`

Every threshold is derived from `fmt`, and no fixed-width constants are used. The reading is the
IEEE one: the layout-derived bias `fmt.bias` rather than `fmt.exponentBias`, and the IEEE NaN and
infinity patterns. It is the value of `x` only when `fmt.isIEEE`. For a custom bias or a
finite-only, maximum-NaN or unsigned-zero encoding, use `toDyadic?`.
-/
@[inline] def ieeeToDyadic? {fmt : FloatFormat} (x : Model fmt) : Option Numerics.Dyadic :=
  if IEEE.isNaN x || IEEE.isInfinite x then
    none
  else
    let s := signBit x
    let e := expField x
    let f := fracField x
    if e == 0 then
      if f == 0 then
        some { negative := s, significand := 0, exponent := 0 }
      else
        some
          { negative := s
            significand := f
            exponent := FloatFormat.ieeeMinSubnormalExponent fmt }
    else
      let significand := pow2 fmt.fracWidth + f
      let exp : Int :=
        Int.ofNat e - Int.ofNat (FloatFormat.ieeeNormalMantissaExpOffset fmt)
      some { negative := s, significand, exponent := exp }

/--
Compiled IEEE finite decoder, with the same IEEE-layout reading as `ieeeToDyadic?`.

The storage word is converted to `Nat` once, then all three fields are extracted from that shared
value. The exponent field alone determines whether an IEEE encoding is exceptional, so the
decoder also avoids the repeated masks and shifts performed by `IEEE.isNaN` and `IEEE.isInfinite`.
-/
@[inline] def Internal.ieeeToDyadic? {fmt : FloatFormat} (x : Model fmt) : Option Numerics.Dyadic :=
  let bits := x.toNatBits
  let e := (bits >>> fmt.fracWidth) &&& FloatFormat.expAllOnesNat fmt
  if e == FloatFormat.expAllOnesNat fmt then
    none
  else
    let s := bits.testBit (fmt.expWidth + fmt.fracWidth)
    let f := bits &&& FloatFormat.fracMaskNat fmt
    if e == 0 then
      if f == 0 then
        some { negative := s, significand := 0, exponent := 0 }
      else
        some
          { negative := s
            significand := f
            exponent := FloatFormat.ieeeMinSubnormalExponent fmt }
    else
      let significand := pow2 fmt.fracWidth + f
      let exp : Int :=
        Int.ofNat e - Int.ofNat (FloatFormat.ieeeNormalMantissaExpOffset fmt)
      some { negative := s, significand, exponent := exp }

/-- The compiler uses the single-pass field decoder while proofs keep `ieeeToDyadic?`. -/
@[csimp] theorem ieeeToDyadic_eq_internal :
    @ieeeToDyadic? = @Internal.ieeeToDyadic? := by
  funext fmt x
  change ieeeToDyadic? x =
    (let e := Internal.expField x
     if e == FloatFormat.expAllOnesNat fmt then
       none
     else
       let s := Internal.signBit x
       let f := Internal.fracField x
       if e == 0 then
         if f == 0 then
           some { negative := s, significand := 0, exponent := 0 }
         else
           some
             { negative := s
               significand := f
               exponent := FloatFormat.ieeeMinSubnormalExponent fmt }
       else
         let significand := pow2 fmt.fracWidth + f
         let exp : Int :=
           Int.ofNat e - Int.ofNat (FloatFormat.ieeeNormalMantissaExpOffset fmt)
         some { negative := s, significand, exponent := exp })
  rw [← expField_eq_internal_apply x, ← signBit_eq_internal_apply x,
    ← fracField_eq_internal_apply x]
  by_cases he : expField x = FloatFormat.expAllOnesNat fmt
  · simp [ieeeToDyadic?, IEEE.isNaN, IEEE.isInfinite, he]
  · simp [ieeeToDyadic?, IEEE.isNaN, IEEE.isInfinite, he]


end Model

end FloatLib.Floats.Formats.BinaryInterchange
