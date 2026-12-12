/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Model.Carrier
public import FloatLib.Kernels.FixedWord.Core.Runtime

/-!
# Native storage for one-word floating-point formats

These are the native storage operations for formats whose whole encoding fits in `UInt64`. No
refinement proofs are here, so native kernels can use them without importing the theorem modules.
Field masks, the implicit bit, the conventional bias, and the storage mask are built with `UInt64`
shifts, which avoids arbitrary-precision powers when the descriptor is a runtime argument.
`Core.Proof` gives their natural-number values under the one-word capacity bound.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model.NativeSmallWord

/--
Capacity contract for native decoding of a complete floating-point storage word.

`NativeSmallWordDiv.divNormal_refines_of_storage` uses this contract: the fields fit in `UInt64`,
while the shared quotient kernel does not need the separate 30-bit bounds of `Eligible`.
-/
def StorageEligible (fmt : FloatFormat) : Prop :=
  fmt.isIEEE = true ∧ fmt.bitWidth ≤ 64

/--
Storage eligibility is decided from the descriptor fields.

Because the conditional is inlined, a dispatcher specialized to a closed descriptor can simplify
the check.
-/
@[inline] instance (fmt : FloatFormat) : Decidable (StorageEligible fmt) :=
  if h : fmt.isIEEE = true ∧ fmt.bitWidth ≤ 64 then isTrue h else isFalse h

/--
Conservative capacity contract retained for `NativeSmallWordDiv.divNormal_refines`.

It implies `StorageEligible` and separately limits both fields to 30 bits. This is not the
dispatch condition for normal division or for the operation-specific addition and product kernels.
-/
def Eligible (fmt : FloatFormat) : Prop :=
  fmt.isIEEE = true ∧
    fmt.bitWidth ≤ 64 ∧
    fmt.expWidth ≤ 30 ∧
    fmt.fracWidth ≤ 30

/-- Check the IEEE descriptor, the 64-bit word bound and the 30-bit bounds on both fields. -/
@[inline] instance (fmt : FloatFormat) : Decidable (Eligible fmt) :=
  if h : fmt.isIEEE = true ∧ fmt.bitWidth ≤ 64 ∧ fmt.expWidth ≤ 30 ∧ fmt.fracWidth ≤ 30 then
    isTrue h
  else
    isFalse h

/-- Convert the carrier to a native word, preserving its value when `fmt.bitWidth ≤ 64`. -/
@[inline] def toWord {fmt : FloatFormat} (x : Model fmt) : UInt64 :=
  UInt64.ofNat x.toNatBits

/--
Mask of the complete storage word: `2 ^ bitWidth - 1` for formats below 64 bits and all ones at
64 bits or more.
-/
@[inline] def storageMask (fmt : FloatFormat) : UInt64 :=
  if fmt.bitWidth < 64 then
    ((1 : UInt64) <<< UInt64.ofNat fmt.bitWidth) - 1
  else
    0xffffffffffffffff

/--
The word `(1 <<< k) - 1` is `2 ^ k - 1` below the word width.

`storageMask_toNat_lt` and the descriptor masks of `Core.Proof` are words of this shape.
-/
theorem powTwo_sub_one_toNat (k : Nat) (hk : k < 64) :
    ((1 : UInt64) <<< UInt64.ofNat k - 1).toNat = 2 ^ k - 1 := by
  have hsize : k < 2 ^ 64 := lt_trans hk (by decide)
  have hpow : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
  have hshift : ((1 : UInt64) <<< UInt64.ofNat k).toNat = 2 ^ k := by
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', UInt64.toNat_one, Nat.mod_eq_of_lt hsize,
      Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpow]
  rw [UInt64.toNat_sub_of_le, hshift, UInt64.toNat_one]
  rw [UInt64.le_iff_toNat_le, hshift, UInt64.toNat_one]
  exact Nat.one_le_two_pow

/-- The exponent mask represents the descriptor's all-ones field below the machine width. -/
theorem exponentMask64_toNat {fmt : FloatFormat} (hw : fmt.expWidth < 64) :
    fmt.exponentMask64.toNat = fmt.expAllOnesNat :=
  powTwo_sub_one_toNat fmt.expWidth hw

/--
The storage mask lies below the format's radix.

This bound lets `ofWord` build its exact-width model word with `BitVec.ofNatLT`, so the
conversion performs no modular reduction and no power computation at runtime.
-/
theorem storageMask_toNat_lt (fmt : FloatFormat) :
    (storageMask fmt).toNat < 2 ^ fmt.bitWidth := by
  unfold storageMask
  split
  · rename_i hlt
    rw [powTwo_sub_one_toNat _ hlt]
    exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
  · rename_i hge
    have hbound : (0xffffffffffffffff : UInt64).toNat < 2 ^ 64 := by decide
    exact lt_of_lt_of_le hbound (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge))

/--
Truncate one native word into an exact-width floating-point carrier.

`storageMask` keeps the low `fmt.bitWidth` bits, and the model word is built with
`BitVec.ofNatLT` from `storageMask_toNat_lt`. The executable body masks the word and converts it
to `Nat`, and the power in its bound belongs to the erased proof. `Core.Proof` shows the value is
`bits.toNat % 2 ^ fmt.bitWidth`.
-/
@[inline] def ofWord {fmt : FloatFormat} (bits : UInt64) : Model fmt :=
  Model.ofBits <|
    BitVec.ofNatLT (bits &&& storageMask fmt).toNat
      (lt_of_le_of_lt
        (by rw [UInt64.toNat_and]; exact Nat.and_le_right)
        (storageMask_toNat_lt fmt))

/--
The conventional IEEE bias `2 ^ (expWidth - 1) - 1` as one machine word.

It is exact for every format that fits one word (`biasWord_toNat` in `Core.Proof`).
-/
@[inline] def biasWord (fmt : FloatFormat) : UInt64 :=
  ((1 : UInt64) <<< (UInt64.ofNat fmt.expWidth - 1)) - 1

/--
The conventional IEEE bias as an integer, read from `biasWord`.

Division compares its unbiased exponent with `1 - biasInt fmt` and `biasInt fmt`, which are the
conventional IEEE normal exponent bounds `ieeeMinNormalExponent` and `ieeeMaxNormalExponent`, and
adds `biasInt fmt` to encode the result. `Core.Proof` proves `biasInt_eq`.
-/
@[inline] def biasInt (fmt : FloatFormat) : Int :=
  Int.ofNat (biasWord fmt).toNat

/-- One-word mask for the stored exponent field, `2 ^ expWidth - 1`, computed by one shift. -/
@[inline] alias exponentMask := FloatFormat.exponentMask64

/-- One-word mask for the stored fraction field, `2 ^ fracWidth - 1`, computed by one shift. -/
@[inline] def fractionMask (fmt : FloatFormat) : UInt64 :=
  ((1 : UInt64) <<< UInt64.ofNat fmt.fracWidth) - 1

/-- Extract the biased exponent using native shifts and masks. -/
@[inline] def exponentField (fmt : FloatFormat) (bits : UInt64) : UInt64 :=
  (bits >>> UInt64.ofNat fmt.fracWidth) &&& exponentMask fmt

/-- Extract the stored fraction field with one native mask. -/
@[inline] def fractionField (fmt : FloatFormat) (bits : UInt64) : UInt64 :=
  bits &&& fractionMask fmt

/-- Read the stored sign bit from a one-word carrier with a machine-word bit test. -/
@[inline] def signField (fmt : FloatFormat) (bits : UInt64) : Bool :=
  FloatLib.Numerics.FixedWord.bitAtWord bits (UInt64.ofNat (fmt.expWidth + fmt.fracWidth))

/-- Pack native sign, exponent, and fraction fields, masking each field to the descriptor width. -/
@[inline] def packFields (fmt : FloatFormat) (sign : Bool)
    (exponent fraction : UInt64) : UInt64 :=
  (if sign then
      (1 : UInt64) <<< UInt64.ofNat (fmt.expWidth + fmt.fracWidth)
    else
      0) |||
    ((exponent &&& exponentMask fmt) <<< UInt64.ofNat fmt.fracWidth) |||
    (fraction &&& fractionMask fmt)

/-- The implicit leading significand bit in one native word. -/
@[inline] def hiddenBit (fmt : FloatFormat) : UInt64 :=
  (1 : UInt64) <<< UInt64.ofNat fmt.fracWidth

/-- Twice the implicit leading significand bit, used to detect rounding carry. -/
@[inline] def carryBit (fmt : FloatFormat) : UInt64 :=
  (1 : UInt64) <<< UInt64.ofNat (fmt.fracWidth + 1)

/--
Decode two normal finite storage words and pass their native fields to a multiplicative kernel.

The callback receives the XOR of the operand signs, followed by both biased exponents and both
normalized significands. Zero, subnormal, and exceptional operands return `none`.
-/
@[always_inline, inline] def withNormalPairWord? (fmt : FloatFormat) {α : Type}
    (xBits yBits : UInt64)
    (kernel : Bool → UInt64 → UInt64 → UInt64 → UInt64 → Option α) :
    Option α :=
  let xExponent := exponentField fmt xBits
  let yExponent := exponentField fmt yBits
  let allOnes := exponentMask fmt
  if xExponent == 0 || xExponent == allOnes ||
      yExponent == 0 || yExponent == allOnes then
    none
  else
    kernel
      (Bool.xor (signField fmt xBits) (signField fmt yBits))
      xExponent yExponent
      (fractionField fmt xBits ||| hiddenBit fmt)
      (fractionField fmt yBits ||| hiddenBit fmt)

/-- `withNormalPairWord?` on the storage words of two model values. -/
@[always_inline, inline] def withNormalPair? {fmt : FloatFormat} {α : Type}
    (x y : Model fmt)
    (kernel : Bool → UInt64 → UInt64 → UInt64 → UInt64 → Option α) :
    Option α :=
  withNormalPairWord? fmt (toWord x) (toWord y) kernel

end Model.NativeSmallWord
end FloatLib.Floats.Formats.BinaryInterchange
