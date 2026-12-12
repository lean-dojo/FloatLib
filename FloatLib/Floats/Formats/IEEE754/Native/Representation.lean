/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module


public import FloatLib.Floats.Formats.IEEE754.Native
public import FloatLib.Floats.Formats.IEEE754.Native.Model
import FloatLib.Floats.Formats.IEEE754.Native.Width

/-!
# Native values through the shared representation bridge

`toFloat32_ofFloat32` and `toFloat_ofFloat` recover every native value, so importing reflects
propositional equality. This is not the IEEE `==` test. In the other direction, the adapters
return the canonicalized word: finite values, infinities, and signed zeros keep their bits, but
NaN signs and payloads need not survive. Importing Lean's `ofBits` of an unsigned word gives the
canonicalization of FloatLib's raw-word import. The native `nan` and `inf` constants import as the
canonical NaN and positive infinity, respectively.
-/

@[expose] public section

namespace FloatLib.Floats.ExecFloat.Binary

open Formats.BinaryInterchange

/-! ## The two native widths -/

native_width_pair
  /-- Importing a native value reads the word in its logical binary32 model. -/
  toModel_ofFloat32 and
  /-- Importing a native value reads the word in its logical binary64 model. -/
  toModel_ofFloat where
@[simp] theorem nativeLaw (value : NativeFloat) :
    toModel (ofNativeFloat value : ConfiguredBinary) = Model.ofNativeFloatModel value.toModel :=
  rfl

native_width_pair
  /-- Exporting binary32 uses the shared packed-model conversion, including NaN normalization. -/
  toModel_toFloat32_eq and
  /-- Exporting binary64 uses the shared packed-model conversion, including NaN normalization. -/
  toModel_toFloat_eq where
theorem nativeLaw (value : ConfiguredBinary) :
    (toNativeFloat value).toModel = Model.toNativeFloatModel (toModel value) :=
  rfl

native_width_pair
  /-- An imported native binary32 value already satisfies Lean's canonical-NaN invariant. -/
  isModelCanonical_ofFloat32 and
  /-- An imported native binary64 value already satisfies Lean's canonical-NaN invariant. -/
  isModelCanonical_ofFloat where
theorem nativeLaw (value : NativeFloat) :
    Model.IsModelCanonical (toModel (ofNativeFloat value : ConfiguredBinary)) :=
  Model.isModelCanonical_ofNativeFloatModel value.toModel

native_width_pair
  /-- Importing and then exporting a native binary32 value gives it back. -/
  toFloat32_ofFloat32 and
  /-- Importing and then exporting a native binary64 value gives it back. -/
  toFloat_ofFloat where
@[simp] theorem nativeLaw (value : NativeFloat) :
    toNativeFloat (ofNativeFloat value : ConfiguredBinary) = value := by
  cases value with
  | ofModel model =>
      change NativeFloat.ofModel (Model.toNativeFloatModel (Model.ofNativeFloatModel model)) = _
      rw [Model.toNativeFloatModel_ofNativeFloatModel]

native_width_pair
  /-- A finite native binary32 value imports to a finite unpacked model. -/
  isFinite_toModel_ofFloat32Model and
  /-- A finite native binary64 value imports to a finite unpacked model. -/
  isFinite_toModel_ofFloatModel where
theorem nativeLaw {x : NativeFloat} (hx : x.isFinite = true) :
    (Model.toModel (Model.ofNativeFloatModel x.toModel)).isFinite = true :=
  hx

native_width_pair
  /-- Lean's binary32 NaN imports as FloatLib's canonical quiet NaN. -/
  toModel_ofFloat32_nan and
  /-- Lean's binary64 NaN imports as FloatLib's canonical quiet NaN. -/
  toModel_ofFloat_nan where
theorem nativeLaw :
    toModel (ofNativeFloat NativeFloat.nan : ConfiguredBinary) =
      Model.canonicalNaN FloatFormat.nativeFormat :=
  Model.ofNativeFloatModel_nan

native_width_pair
  /-- Lean's binary32 infinity imports as FloatLib's positive infinity. -/
  toModel_ofFloat32_inf and
  /-- Lean's binary64 infinity imports as FloatLib's positive infinity. -/
  toModel_ofFloat_inf where
theorem nativeLaw :
    toModel (ofNativeFloat NativeFloat.inf : ConfiguredBinary) =
      Model.posInf FloatFormat.nativeFormat :=
  Model.ofNativeFloatModel_inf

/-! ## Raw words and equality -/

native_width_pair
  /-- Importing `Float32.ofBits word` gives the canonicalized model of `ofBits32 word`. -/
  toModel_ofFloat32_ofBits and
  /-- Importing `Float.ofBits word` gives the canonicalized model of `ofBits64 word`. -/
  toModel_ofFloat_ofBits where
theorem nativeLaw (word : StoredWord) :
    toModel (ofNativeFloat (NativeFloat.ofBits word) : ConfiguredBinary) =
      Model.canonicalizeModel (toModel (ofNativeBits word)) := rfl

native_width_pair
  /-- Importing binary32 reflects propositional equality, not IEEE `==`. -/
  ofFloat32_injective and
  /-- Importing binary64 reflects propositional equality, not IEEE `==`. -/
  ofFloat_injective where
theorem nativeLaw :
    Function.Injective (fun value : NativeFloat => (ofNativeFloat value : ConfiguredBinary)) :=
  (show Function.LeftInverse (fun word : ConfiguredBinary => toNativeFloat word)
    (fun value : NativeFloat => (ofNativeFloat value : ConfiguredBinary)) from
      toNativeFloat_ofNativeFloat).injective

end FloatLib.Floats.ExecFloat.Binary
