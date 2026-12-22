/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Format.Runtime

/-!
# Exact-width binary format storage

This module gives the layout masks of a validated `FloatFormat` as exact-width `BitVec` values.
Sign, exponent, significand, and payload masks are defined once here, so packing code does not
rebuild them with ad hoc shifts. They describe logical layout only. Choosing `UInt8`, `UInt16`,
`UInt32`, `UInt64`, or arbitrary-width storage belongs to the configured execution layer.

Compiled code makes a storage word and the masks by shifts (`ofWordNat_eq_internal`, a `csimp`
lemma), so a format whose words and masks are below `2 ^ 63` never forms a power of two as a big
integer when a value is classified or a field is read.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace FloatFormat

/-- Pack a `Nat` pattern into the format's exact-width storage word. -/
@[inline] def ofWordNat (fmt : FloatFormat) (n : Nat) : ExecWord fmt :=
  BitVec.ofNat fmt.bitWidth n

/-- A number whose bits from the storage width up are zero fits the storage word. -/
theorem lt_storage_of_shiftRight_eq_zero {fmt : FloatFormat} {n : Nat}
    (h : n >>> fmt.bitWidth = 0) : n < 2 ^ fmt.bitWidth := by
  rw [Nat.shiftRight_eq_div_pow] at h
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 h

/--
Compiled implementation of `ofWordNat`. A pattern that fits the word is stored as it is, which a
shift decides, and a longer one is reduced modulo a power of two that a shift makes.
-/
@[inline] def Internal.ofWordNat (fmt : FloatFormat) (n : Nat) : ExecWord fmt :=
  if h : n >>> fmt.bitWidth = 0 then
    BitVec.ofNatLT n (lt_storage_of_shiftRight_eq_zero h)
  else
    BitVec.ofNatLT (n % Nat.shiftLeft 1 fmt.bitWidth) (by
      have hpow : Nat.shiftLeft 1 fmt.bitWidth = 2 ^ fmt.bitWidth := Nat.one_shiftLeft _
      rw [hpow]
      exact Nat.mod_lt n (Nat.two_pow_pos _))

/-- Compiler substitution of the reduction to the storage width by the shift kernel. -/
@[csimp] theorem ofWordNat_eq_internal : ofWordNat = Internal.ofWordNat := by
  funext fmt n
  apply BitVec.eq_of_toNat_eq
  unfold ofWordNat Internal.ofWordNat
  split
  next h => simp [Nat.mod_eq_of_lt (lt_storage_of_shiftRight_eq_zero h)]
  next => simp [Nat.shiftLeft_eq]

/-- Exponent all-ones as storage word. -/
@[inline] def expAllOnes (fmt : FloatFormat) : ExecWord fmt :=
  ofWordNat fmt (expAllOnesNat fmt)

/-- Fraction mask as storage word. -/
@[inline] def fracMask (fmt : FloatFormat) : ExecWord fmt :=
  ofWordNat fmt (fracMaskNat fmt)

/-- Shifted exponent mask as storage word. -/
@[inline] def expMask (fmt : FloatFormat) : ExecWord fmt :=
  ofWordNat fmt (expMaskNat fmt)

/-- Sign-bit mask as storage word. -/
@[inline] def signMask (fmt : FloatFormat) : ExecWord fmt :=
  ofWordNat fmt (signMaskNat fmt)

/-- The exact-width sign mask decodes to its unique top-bit power of two. -/
@[simp] theorem signMask_toNat (fmt : FloatFormat) :
    (signMask fmt).toNat = 2 ^ (bitWidth fmt - 1) := by
  unfold signMask ofWordNat signMaskNat signBitIndex
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact Nat.pow_lt_pow_right (by decide) (Nat.sub_one_lt (by
    unfold bitWidth
    omega))

/-- The sign-bit mask is nonzero for every valid format descriptor. -/
@[simp] theorem signMask_ne_zero (fmt : FloatFormat) :
    signMask fmt ≠ 0#fmt.bitWidth := by
  intro hzero
  have hnat := congrArg BitVec.toNat hzero
  rw [signMask_toNat] at hnat
  simp at hnat

/-- Quiet-NaN bit as storage word. -/
@[inline] def quietBit (fmt : FloatFormat) : ExecWord fmt :=
  ofWordNat fmt (quietBitNat fmt)

end FloatFormat
end FloatLib.Floats.Formats.BinaryInterchange
