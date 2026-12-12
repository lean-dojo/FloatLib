/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module


public import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog
public import FloatLib.Floats.Formats.IEEE754.Native.Model.Representation

import FloatLib.Floats.Formats.BinaryInterchange.Model.Packing.Special
import FloatLib.Floats.Formats.IEEE754.Native.Width

/-!
# Packed native floating-point models

Below, conversions connect the descriptor-indexed `Model` to Lean's packed binary32 and
binary64 models. Coming from a native model, every bit survives. Going to one, NaN signs and
payloads are canonicalized, because Lean's packed-value invariant requires it.

Lean has public `nan` and `inf` constants for `Float32`, `Float`, and their packed models, and its
generic format invariant asks for at least two exponent bits. That's enough for both native widths
to share the representation and constant proofs below.

The generic representation lemmas imported here keep this normalization apart from arithmetic
refinement. They're about Lean's logical definitions, so they assume nothing about native machine
instructions and select no floating-point backend.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model

open Float.Model (UnpackedFloat)

/-! ## The two native widths -/

native_width_pair
  /-- Read the exact canonical word stored by Lean's packed binary32 model. -/
  ofFloat32Model and
  /-- Read the exact canonical word stored by Lean's packed binary64 model. -/
  ofFloatModel where
@[inline] def nativeLaw (value : NativeFloat.Model) : Model FloatFormat.nativeFormat :=
  ofModelBits value.toBits.toBitVec

native_width_pair
  /-- Pack binary32 bits into Lean's model, canonicalizing any NaN sign and payload. -/
  toFloat32Model and
  /-- Pack binary64 bits into Lean's model, canonicalizing any NaN sign and payload. -/
  toFloatModel where
@[inline] def nativeLaw (value : Model FloatFormat.nativeFormat) : NativeFloat.Model :=
  NativeFloat.Model.pack (toModel value)

native_width_pair
  /-- Native packed binary32 always satisfies the generic canonical-word invariant. -/
  isModelCanonical_ofFloat32Model and
  /-- Native packed binary64 always satisfies the generic canonical-word invariant. -/
  isModelCanonical_ofFloatModel where
theorem nativeLaw (value : NativeFloat.Model) :
    IsModelCanonical (ofNativeFloatModel value) :=
  value.valid

native_width_pair
  /-- Packing identifies `Float32.Model` bijectively with the canonical binary32 words. -/
  binary32CanonicalWordEquiv and
  /-- Packing identifies `Float.Model` bijectively with the canonical binary64 words. -/
  binary64CanonicalWordEquiv where
def nativeLaw : CanonicalWordEquiv .nativeFormat NativeFloat.Model where
  toFun value := ⟨ofNativeFloatModel value, isModelCanonical_ofNativeFloatModel value⟩
  invFun word := ⟨StoredWord.ofBitVec (toModelBits word.val), word.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

native_width_pair
  /-- Unpacking the exact native binary32 word agrees with Lean's unpacked interpretation. -/
  toModel_ofFloat32Model and
  /-- Unpacking the exact native binary64 word agrees with Lean's unpacked interpretation. -/
  toModel_ofFloatModel where
@[simp] theorem nativeLaw (value : NativeFloat.Model) :
    toModel (ofNativeFloatModel value) = value.unpack :=
  rfl

native_width_pair
  /-- Packing an unpacked value agrees across the binary32 representation boundary. -/
  ofFloat32Model_pack and
  /-- Packing an unpacked value agrees across the binary64 representation boundary. -/
  ofFloatModel_pack where
@[simp] theorem nativeLaw (value : UnpackedFloat) :
    ofNativeFloatModel (NativeFloat.Model.pack value) = ofModel FloatFormat.nativeFormat value :=
  rfl

native_width_pair
  /-- Converting to a packed native model and back does NaN canonicalization and nothing else. -/
  ofFloat32Model_toFloat32Model and
  /-- Converting to a packed native model and back does NaN canonicalization and nothing else. -/
  ofFloatModel_toFloatModel where
@[simp] theorem nativeLaw (value : Model FloatFormat.nativeFormat) :
    ofNativeFloatModel (toNativeFloatModel value) = canonicalizeModel value :=
  rfl

native_width_pair
  /-- Reading the exact binary32 word loses no information from a native packed model. -/
  ofFloat32Model_injective and
  /-- Reading the exact binary64 word loses no information from a native packed model. -/
  ofFloatModel_injective where
theorem nativeLaw : Function.Injective ofNativeFloatModel :=
  CanonicalWordEquiv.read_injective nativeFormatCanonicalWordEquiv

native_width_pair
  /-- Every native binary32 model round-trips unchanged through FloatLib's representation. -/
  toFloat32Model_ofFloat32Model and
  /-- Every native binary64 model round-trips unchanged through FloatLib's representation. -/
  toFloatModel_ofFloatModel where
@[simp] theorem nativeLaw (value : NativeFloat.Model) :
    toNativeFloatModel (ofNativeFloatModel value) = value :=
  CanonicalWordEquiv.write_read nativeFormatCanonicalWordEquiv value

native_width_pair
  /-- Canonicalization does not change the unpacked interpretation of a binary32 conversion. -/
  unpack_toFloat32Model and
  /-- Canonicalization does not change the unpacked interpretation of a binary64 conversion. -/
  unpack_toFloatModel where
@[simp] theorem nativeLaw (value : Model FloatFormat.nativeFormat) :
    (toNativeFloatModel value).unpack = toModel value :=
  toModel_canonicalizeModel value

native_width_pair
  /-- Packing already packed model output agrees with the direct binary32 model constructor. -/
  toFloat32Model_ofModel and
  /-- Packing already packed model output agrees with the direct binary64 model constructor. -/
  toFloatModel_ofModel where
@[simp] theorem nativeLaw (value : UnpackedFloat) :
    toNativeFloatModel (ofModel FloatFormat.nativeFormat value) = NativeFloat.Model.pack value := by
  rw [← ofNativeFloatModel_pack, toNativeFloatModel_ofNativeFloatModel]

native_width_pair
  /-- Equality of packed binary32 conversions is equality of their unpacked interpretations. -/
  toFloat32Model_eq_iff and
  /-- Equality of packed binary64 conversions is equality of their unpacked interpretations. -/
  toFloatModel_eq_iff where
theorem nativeLaw (left right : Model FloatFormat.nativeFormat) :
    toNativeFloatModel left = toNativeFloatModel right ↔ toModel left = toModel right :=
  CanonicalWordEquiv.write_eq_iff nativeFormatCanonicalWordEquiv left right

/-! ## Native constants -/

native_width_pair
  /-- Lean's binary32 NaN has FloatLib's canonical IEEE quiet-NaN word. -/
  ofFloat32Model_nan and
  /-- Lean's binary64 NaN has FloatLib's canonical IEEE quiet-NaN word. -/
  ofFloatModel_nan where
@[simp] theorem nativeLaw :
    ofNativeFloatModel NativeFloat.Model.nan = canonicalNaN FloatFormat.nativeFormat :=
  rfl

native_width_pair
  /-- Lean's positive binary32 infinity has the ordinary all-ones-exponent encoding. -/
  ofFloat32Model_inf and
  /-- Lean's positive binary64 infinity has the ordinary all-ones-exponent encoding. -/
  ofFloatModel_inf where
@[simp] theorem nativeLaw :
    ofNativeFloatModel NativeFloat.Model.inf = posInf FloatFormat.nativeFormat :=
  (posInf_eq_ofModel_infinity _).symm

native_width_pair
  /-- The binary32 NaN constant converts back to Lean's packed NaN. -/
  toFloat32Model_canonicalNaN and
  /-- The binary64 NaN constant converts back to Lean's packed NaN. -/
  toFloatModel_canonicalNaN where
@[simp] theorem nativeLaw :
    toNativeFloatModel (canonicalNaN FloatFormat.nativeFormat) = NativeFloat.Model.nan := by
  rw [← ofNativeFloatModel_nan, toNativeFloatModel_ofNativeFloatModel]

native_width_pair
  /-- The binary32 positive-infinity constant converts back to Lean's packed infinity. -/
  toFloat32Model_posInf and
  /-- The binary64 positive-infinity constant converts back to Lean's packed infinity. -/
  toFloatModel_posInf where
@[simp] theorem nativeLaw :
    toNativeFloatModel (posInf FloatFormat.nativeFormat) = NativeFloat.Model.inf := by
  rw [← ofNativeFloatModel_inf, toNativeFloatModel_ofNativeFloatModel]

native_width_pair
  /-- Lean's native binary32 NaN denotes the unpacked model's single NaN value. -/
  toModel_ofFloat32Model_nan and
  /-- Lean's native binary64 NaN denotes the unpacked model's single NaN value. -/
  toModel_ofFloatModel_nan where
theorem nativeLaw :
    toModel (ofNativeFloatModel NativeFloat.nan.toModel) = UnpackedFloat.notANumber := by
  change toModel (ofNativeFloatModel NativeFloat.Model.nan) = _
  rw [ofNativeFloatModel_nan, toModel_canonicalNaN]

native_width_pair
  /-- Lean's native binary32 infinity denotes positive infinity in the unpacked model. -/
  toModel_ofFloat32Model_inf and
  /-- Lean's native binary64 infinity denotes positive infinity in the unpacked model. -/
  toModel_ofFloatModel_inf where
theorem nativeLaw :
    toModel (ofNativeFloatModel NativeFloat.inf.toModel) = UnpackedFloat.infinity .positive :=
  unpack_pack_infinity _ _

end FloatLib.Floats.Formats.BinaryInterchange.Model
