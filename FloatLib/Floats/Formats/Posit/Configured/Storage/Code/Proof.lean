/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.Posit.Configured.Storage.Code.Runtime

/-!
# Packing equivalence for configured posits

A configured posit may live in a byte, a native word, a fixed pair of limbs, or a wide carrier,
and since its public model is the same whichever one it uses, packing and decoding have to be
lossless for every storage plan.

The mutual-inverse theorems here settle that once, by case analysis on the plan. Codec instances
and arithmetic capabilities all reuse them, so there are no width-specific conversion proofs to
drift apart.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.Posit.Configured

open FloatLib.Numerics

namespace Code

variable {format : Format} {plan : StoragePlan format}

/-- Decoding a freshly packed posit model returns that exact model. -/
@[simp, grind =] theorem toModel_ofModel (value : Model format) :
    toModel (plan := plan) (ofModel (plan := plan) value) = value := by
  cases plan with
  | byte width_le =>
      simp only [toModel, ofModel, StaticStorage.ByteCode.toNat_ofNat]
      exact Model.ofNatBits_toNatBits value
  | word16 width_le =>
      simp only [toModel, ofModel, StaticStorage.Word16Code.toNat_ofNat]
      exact Model.ofNatBits_toNatBits value
  | word32 width_le =>
      simp only [toModel, ofModel, StaticStorage.Word32Code.toNat_ofNat]
      exact Model.ofNatBits_toNatBits value
  | word64 width_le =>
      simp only [toModel, ofModel, StaticStorage.Word64Code.toNat_ofNat]
      exact Model.ofNatBits_toNatBits value
  | pair width_le =>
      simp only [toModel, ofModel]
      rw [FloatLib.Numerics.FixedWord.UInt128.toNat_ofNat
        value.toNatBits
        (bits_lt_storage_capacity format value.toNatBits 128
          (Model.toNatBits_lt_modulus value) width_le)]
      exact Model.ofNatBits_toNatBits value
  | wide =>
      rfl

/-- Repacking a decoded posit code returns the original packed code. -/
@[simp, grind =] theorem ofModel_toModel (code : Code plan) :
    ofModel (plan := plan) (toModel code) = code := by
  cases plan with
  | byte width_le =>
      apply Subtype.ext
      apply UInt8.toNat_inj.mp
      change (UInt8.ofNat (Model.ofNatBits code.val.toNat).toNatBits).toNat = code.val.toNat
      rw [Model.toNatBits_ofNatBits_of_lt code.val.toNat code.property]
      exact congrArg UInt8.toNat (@UInt8.ofNat_toNat code.val)
  | word16 width_le =>
      apply Subtype.ext
      apply UInt16.toNat_inj.mp
      change (UInt16.ofNat (Model.ofNatBits code.val.toNat).toNatBits).toNat = code.val.toNat
      rw [Model.toNatBits_ofNatBits_of_lt code.val.toNat code.property]
      exact congrArg UInt16.toNat (@UInt16.ofNat_toNat code.val)
  | word32 width_le =>
      apply Subtype.ext
      apply UInt32.toNat_inj.mp
      change (UInt32.ofNat (Model.ofNatBits code.val.toNat).toNatBits).toNat = code.val.toNat
      rw [Model.toNatBits_ofNatBits_of_lt code.val.toNat code.property]
      exact congrArg UInt32.toNat (@UInt32.ofNat_toNat code.val)
  | word64 width_le =>
      apply Subtype.ext
      apply UInt64.toNat_inj.mp
      change (UInt64.ofNat (Model.ofNatBits code.val.toNat).toNatBits).toNat = code.val.toNat
      rw [Model.toNatBits_ofNatBits_of_lt code.val.toNat code.property]
      exact congrArg UInt64.toNat (@UInt64.ofNat_toNat code.val)
  | pair width_le =>
      apply Subtype.ext
      apply FloatLib.Numerics.FixedWord.UInt128.toNat_injective
      change
        (FloatLib.Numerics.FixedWord.UInt128.ofNat
          (Model.ofNatBits code.val.toNat).toNatBits).toNat =
            code.val.toNat
      rw [Model.toNatBits_ofNatBits_of_lt code.val.toNat code.property]
      exact
        FloatLib.Numerics.FixedWord.UInt128.toNat_ofNat code.val.toNat
          (lt_of_lt_of_le code.property
            (by
              unfold Format.modulus
              exact Nat.pow_le_pow_right (by decide) width_le))
  | wide =>
      rfl

end Code

end FloatLib.Floats.Formats.Posit.Configured
