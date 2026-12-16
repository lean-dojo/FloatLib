/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.Posit.Configured.Backend.FixedWords.Word32.Raw
public import FloatLib.Floats.Formats.Posit.Configured.Storage.Family.Runtime -- shake: keep (public reexport)

/-!
# Configured `UInt32` runtime for packed posits

Each wrapper calls an unboxed raw kernel and rebuilds the statically selected `UInt32` carrier
around the result, with range proofs that Lean erases when it compiles and a semantic refinement
that lives in `Word32.Proof`.

We keep this monomorphic boundary visible on purpose, because it preserves the compiler's direct
`UInt32` calling convention. Arithmetic itself is shared in `FixedWords.Kernels`. So the file has
no width-specific algorithm and no fallback, just the small adapter the configured carrier needs.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.Posit.Configured.Backend.Word32

variable {format : Format}

/-- Add two posits held in their packed `UInt32` carrier. -/
@[always_inline] def add
    (width_le : format.bits ≤ 32)
    (left right :
      FloatLib.Floats.ExecFloat
        (Family format (Code (.word32 width_le)) (.word32 width_le))) :
    FloatLib.Floats.ExecFloat
      (Family format (Code (.word32 width_le)) (.word32 width_le)) :=
  FloatLib.Floats.ExecFloat.ofRaw
    ⟨addRaw format width_le left.raw.val right.raw.val left.raw.property right.raw.property,
      FixedWords.addRaw_lt_modulus FixedWords.uint32Carrier
        width_le left.raw.val right.raw.val left.raw.property right.raw.property⟩

/-- Subtract two posits held in their packed `UInt32` carrier. -/
@[always_inline] def sub
    (width_le : format.bits ≤ 32)
    (left right :
      FloatLib.Floats.ExecFloat
        (Family format (Code (.word32 width_le)) (.word32 width_le))) :
    FloatLib.Floats.ExecFloat
      (Family format (Code (.word32 width_le)) (.word32 width_le)) :=
  FloatLib.Floats.ExecFloat.ofRaw
    ⟨subRaw format width_le left.raw.val right.raw.val left.raw.property right.raw.property,
      FixedWords.subRaw_lt_modulus FixedWords.uint32Carrier
        width_le left.raw.val right.raw.val left.raw.property right.raw.property⟩

/-- Multiply two posits held in their packed `UInt32` carrier. -/
@[always_inline] def mul
    (width_le : format.bits ≤ 32)
    (left right :
      FloatLib.Floats.ExecFloat
        (Family format (Code (.word32 width_le)) (.word32 width_le))) :
    FloatLib.Floats.ExecFloat
      (Family format (Code (.word32 width_le)) (.word32 width_le)) :=
  FloatLib.Floats.ExecFloat.ofRaw
    ⟨mulRaw format width_le left.raw.val right.raw.val left.raw.property right.raw.property,
      FixedWords.mulRaw_lt_modulus FixedWords.uint32Carrier
        width_le left.raw.val right.raw.val
        left.raw.property right.raw.property⟩

/-- Divide two posits held in their packed `UInt32` carrier. -/
@[always_inline] def div
    (width_le : format.bits ≤ 32)
    (left right :
      FloatLib.Floats.ExecFloat
        (Family format (Code (.word32 width_le)) (.word32 width_le))) :
    FloatLib.Floats.ExecFloat
      (Family format (Code (.word32 width_le)) (.word32 width_le)) :=
  FloatLib.Floats.ExecFloat.ofRaw
    ⟨divRaw format width_le left.raw.val right.raw.val left.raw.property right.raw.property,
      FixedWords.divRaw_lt_modulus FixedWords.uint32Carrier
        width_le left.raw.val right.raw.val
        left.raw.property right.raw.property⟩

/-- Take the square root of a posit held in its packed `UInt32` carrier. -/
@[always_inline] def sqrt
    (width_le : format.bits ≤ 32)
    (value :
      FloatLib.Floats.ExecFloat
        (Family format (Code (.word32 width_le)) (.word32 width_le))) :
    FloatLib.Floats.ExecFloat
      (Family format (Code (.word32 width_le)) (.word32 width_le)) :=
  FloatLib.Floats.ExecFloat.ofRaw
    ⟨sqrtRaw format width_le value.raw.val value.raw.property,
      FixedWords.sqrtRaw_lt_modulus FixedWords.uint32Carrier
        width_le value.raw.val value.raw.property⟩

/-- Fused multiply-add for posits held in their packed `UInt32` carrier. -/
@[always_inline] def fma
    (width_le : format.bits ≤ 32)
    (left right addend :
      FloatLib.Floats.ExecFloat
        (Family format (Code (.word32 width_le)) (.word32 width_le))) :
    FloatLib.Floats.ExecFloat
      (Family format (Code (.word32 width_le)) (.word32 width_le)) :=
  FloatLib.Floats.ExecFloat.ofRaw
    ⟨fmaRaw format width_le left.raw.val right.raw.val addend.raw.val
        left.raw.property right.raw.property addend.raw.property,
      FixedWords.fmaRaw_lt_modulus FixedWords.uint32Carrier
        width_le left.raw.val right.raw.val addend.raw.val
        left.raw.property right.raw.property addend.raw.property⟩

end FloatLib.Floats.Formats.Posit.Configured.Backend.Word32
