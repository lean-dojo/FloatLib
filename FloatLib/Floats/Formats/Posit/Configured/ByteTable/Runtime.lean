/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.ExecFloat.Backends.Compiled.TinyTable.Generic.Certified
public import FloatLib.Floats.Formats.Posit.Configured.Storage.Family.Runtime -- shake: keep (public reexport)

/-!
# Runtime support for byte-sized posit tables

All byte-sized posit tables share one finite encoding and execute on their configured carrier.
This module holds just those two pieces. We keep certified table construction and the
correctness proofs in their own modules, so a consumer can depend on the smallest layer that does
the job.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.Posit.Configured.ByteTable

open FloatLib.Floats.ExecFloat
open FloatLib.Floats.ExecFloat.Backend

variable {format : Format}

/--
The byte encoding's radix, definitionally equal to the public carrier's modulus.

This wrapper stays intact until compiler simplification substitutes a native shift.
-/
@[noinline] def byteRadix (format : Format) (_ : format.bits ≤ 8) : Nat :=
  format.modulus

/-- Native radix computation. A `UInt16` shift is wide enough for the largest radix, 256. -/
@[inline] private def byteRadixShift (format : Format) (_ : format.bits ≤ 8) : Nat :=
  ((1 : UInt16) <<< UInt16.ofNat format.bits).toNat

/-- The native shift gives the same radix as `byteRadix` for every byte-sized format. -/
-- grind: no rule; this theorem selects an equivalent runtime implementation.
@[local csimp] private theorem byteRadix_eq_byteRadixShift : byteRadix = byteRadixShift := by
  funext format width_le
  have hbits : (UInt16.ofNat format.bits).toNat = format.bits :=
    UInt16.toNat_ofNat_of_lt' (width_le.trans_lt (by decide))
  have hmod : format.bits % 16 = format.bits :=
    Nat.mod_eq_of_lt (width_le.trans_lt (by decide))
  have hpow : 2 ^ format.bits < 2 ^ 16 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) width_le).trans_lt (by decide)
  simp only [byteRadix, byteRadixShift, Format.modulus, UInt16.toNat_shiftLeft, hbits,
    hmod, show (1 : UInt16).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.mod_eq_of_lt hpow]

/-- The exact posit model as a proved finite byte encoding. -/
@[inline] def encoding (format : Format) (width_le : format.bits ≤ 8) :
    TinyTable.Encoding (Model format) where
  radix := byteRadix format width_le
  radix_pos := Nat.two_pow_pos format.bits
  radix_le_byte := by
    simpa only [byteRadix, Format.modulus, show 256 = 2 ^ 8 by decide] using
      (Nat.pow_le_pow_right (by decide : 0 < 2) width_le)
  decode code := Model.ofNatBits code.val
  encode value := ⟨value.toNatBits, Model.toNatBits_lt_modulus value⟩
  decode_encode value := Model.ofNatBits_toNatBits value
  encode_decode code := by
    apply Fin.ext
    exact Model.toNatBits_ofNatBits_of_lt code.val code.isLt

/-! ## Direct configured-carrier execution -/

/-- Execute a certified binary table on the public byte carrier. -/
@[always_inline, inline] def runBinary
    {modelSpec : Model format → Model format → Model format}
    (width_le : format.bits ≤ 8)
    (kernel : TinyTable.CertifiedBinary (encoding format width_le) modelSpec)
    (left right :
      FloatLib.Floats.ExecFloat
        (Family format (Code (.byte width_le)) (.byte width_le))) :
    FloatLib.Floats.ExecFloat
      (Family format (Code (.byte width_le)) (.byte width_le)) :=
  FloatLib.Floats.ExecFloat.applyBinary kernel.run left right

/-- Execute a certified unary table on the public byte carrier. -/
@[always_inline, inline] def runUnary
    {modelSpec : Model format → Model format}
    (width_le : format.bits ≤ 8)
    (kernel : TinyTable.CertifiedUnary (encoding format width_le) modelSpec)
    (value :
      FloatLib.Floats.ExecFloat
        (Family format (Code (.byte width_le)) (.byte width_le))) :
    FloatLib.Floats.ExecFloat
      (Family format (Code (.byte width_le)) (.byte width_le)) :=
  FloatLib.Floats.ExecFloat.applyUnary kernel.run value

/-- Execute a certified ternary table on the public byte carrier. -/
@[always_inline, inline] def runTernary
    {modelSpec : Model format → Model format → Model format → Model format}
    (width_le : format.bits ≤ 8)
    (kernel : TinyTable.CertifiedTernary (encoding format width_le) modelSpec)
    (left right addend :
      FloatLib.Floats.ExecFloat
        (Family format (Code (.byte width_le)) (.byte width_le))) :
    FloatLib.Floats.ExecFloat
      (Family format (Code (.byte width_le)) (.byte width_le)) :=
  FloatLib.Floats.ExecFloat.applyTernary kernel.run left right addend

end FloatLib.Floats.Formats.Posit.Configured.ByteTable
