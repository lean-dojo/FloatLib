/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module


public import FloatLib.Kernels.Execution.Proof -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.BinaryInterchange.Configured.NativeDispatch
public import FloatLib.Floats.Formats.BinaryInterchange.Configured.Plan.Instances -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.LeanModel.Compare
public import FloatLib.Floats.Formats.IEEE754.Native.Representation

import FloatLib.Floats.Formats.BinaryInterchange.Configured.Rounding.Proof
import FloatLib.Floats.Formats.IEEE754.Native.Width

/-!
# Square-root agreement with Lean's floating-point model

For every input of an IEEE descriptor, FloatLib's square root matches
the Lean logical model under the native floating-point types once NaNs are canonicalized, and
canonicalization forgets only NaN payloads and signs. It keeps all numeric bits, the sign of zero
included, so `sqrt (-0)` is `-0` in both. This model equality doesn't verify the machine
instructions that compiled native operations run. The configured square root is the first-order
instance of `Configured.NativeDispatch`, the one a client that imports `Configured` elaborates.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model

open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat

/--
OR-ing any word into one with an all-ones exponent keeps that exponent, and the result is a NaN
once either operand has a nonzero mantissa.
-/
private theorem unpack_or_eq_notANumber (spec : Format) {x y : BitVec spec.numBits}
    (he : unpackExponent x = -1#_)
    (hm : unpackMantissa x ≠ 0#_ ∨ unpackMantissa y ≠ 0#_) :
    unpack spec (x ||| y) = .notANumber := by
  have hm' : unpackMantissa (x ||| y) ≠ 0#_ := by
    simpa [unpackMantissa, BitVec.extractLsb'_or, BitVec.or_eq_zero_iff] using
      (show ¬(unpackMantissa x = 0#_ ∧ unpackMantissa y = 0#_) from fun h =>
        hm.elim (· h.1) (· h.2))
  have he' : unpackExponent (x ||| y) = -1#_ := by
    simp only [unpackExponent, BitVec.extractLsb'_or]
    change unpackExponent x ||| unpackExponent y = -1#_
    simp [he, BitVec.neg_one_eq_allOnes]
  simp [unpack, he', hm']

private theorem unpack_nan_or (spec : Format) (x y : BitVec spec.numBits)
    (hx : unpack spec x = .notANumber) : unpack spec (x ||| y) = .notANumber := by
  have he : unpackExponent x = -1#_ := by
    by_contra he
    simp only [unpack, he, ite_false] at hx
    split at hx <;> simp_all only [BitVec.zero_eq_neg_one_iff, BitVec.toNat_ofNat, Nat.zero_mod,
      CharP.cast_eq_zero, zero_sub, neg_add_rev, BitVec.toNat_append, pow_one, Nat.mod_succ,
      reduceCtorEq]
    split at hx <;> simp_all
  have hm : unpackMantissa x ≠ 0#_ := by
    intro hm
    simp [unpack, he, hm] at hx
  exact unpack_or_eq_notANumber spec he (Or.inl hm)

private theorem canonicalizeModel_quietNaN {fmt : FloatFormat} (hfmt : fmt.isIEEE = true)
    (x : Model fmt) (hx : isNaN x = true) :
    canonicalizeModel (quietNaN x) = ofModel fmt .notANumber := by
  have hencoding := ((FloatFormat.isIEEE_eq_true_iff fmt).mp hfmt).1
  have hnan : IEEE.isNaN x = true := by simpa [isNaN, hencoding] using hx
  unfold canonicalizeModel
  apply congrArg (ofModel fmt)
  simp only [quietNaN, hencoding, hnan, ite_true]
  exact unpack_nan_or (FloatFormat.toModel fmt) (toModelBits x) (FloatFormat.quietBit fmt)
    (toModel_of_isNaN hfmt x hx)

/--
Square root agrees with Lean's model on every input of an IEEE format after NaN
canonicalization. The equality keeps signed zeros and covers negative arguments, infinities, and
both kinds of NaN.
-/
theorem canonicalizeModel_sqrt_eq_model {fmt : FloatFormat} (hfmt : fmt.isIEEE = true)
    (x : Model fmt) :
    canonicalizeModel (sqrt x) =
      ofModel fmt (UnpackedFloat.sqrt (FloatFormat.toModel fmt) (toModel x)) := by
  rw [Proof.sqrt_eq_spec]
  cases hnan : isNaN x with
  | true =>
      simp [Spec.sqrt, chooseNaN1, hnan, canonicalizeModel_quietNaN hfmt x hnan,
        toModel_of_isNaN hfmt x hnan, UnpackedFloat.sqrt]
  | false =>
      have hcanonical :
          canonicalizeModel (invalidResult fmt) = ofModel fmt .notANumber := by
        rw [invalidResult_eq_canonicalNaN_of_isIEEE fmt hfmt]
        exact congrArg (ofModel fmt) (toModel_canonicalNaN fmt)
      cases hinf : isInfinite x with
      | true =>
          rw [toModel_of_isInfinite hfmt x hinf]
          cases hsign : signBit x <;>
            simp [Spec.sqrt, chooseNaN1, hnan, hinf, hsign, modelSign,
              UnpackedFloat.sqrt, hcanonical, nativeOverflow_eq_signedInf_of_isIEEE fmt hfmt,
              posInf_eq_ofModel_infinity]
      | false =>
          cases hzero : isZero x with
          | true =>
              have hm := toModel_of_isZero hfmt x hzero
              simp [Spec.sqrt, chooseNaN1, hnan, hinf, hzero, hm, UnpackedFloat.sqrt,
                canonicalizeModel]
          | false =>
              have hfinite := isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false
                x hnan hinf
              cases hsign : signBit x with
              | false =>
                  rw [Spec.sqrt_eq_model hfmt x hfinite hsign,
                    canonicalizeModel_ofModel]
              | true =>
                  obtain ⟨d, hd⟩ := exists_toDyadic?_of_isFinite hfinite
                  have hd0 : d.significand ≠ 0 := by
                    intro heq
                    have := isZero_eq_true_of_toDyadic?_some_of_mant_eq_zero hd heq
                    simp [hzero] at this
                  have hm := toModel_eq_finite_of_ieeeToDyadic?_eq_some x
                    d.negative d.significand d.exponent hd0
                    (by simpa [toDyadic?, hfmt] using hd)
                  have hs : d.negative = true :=
                    (sign_eq_signBit_of_toDyadic?_some hd).trans hsign
                  simp [Spec.sqrt, chooseNaN1, hnan, hinf, hzero, hsign, hm, hs,
                    modelSign, UnpackedFloat.sqrt, hcanonical]

native_width_pair
  /-- Exporting a binary32 square root gives the square root of the exported Lean model. -/
  toFloat32Model_sqrt and
  /-- Exporting a binary64 square root gives the square root of the exported Lean model. -/
  toFloatModel_sqrt where
theorem nativeLaw (x : Model FloatFormat.nativeFormat) :
    toNativeFloatModel (sqrt x) = (toNativeFloatModel x).sqrt := by
  have h := congrArg toNativeFloatModel (canonicalizeModel_sqrt_eq_model (by decide) x)
  have hc : toNativeFloatModel (canonicalizeModel (sqrt x)) = toNativeFloatModel (sqrt x) :=
    congrArg NativeFloat.Model.pack (toModel_canonicalizeModel _)
  rw [hc, toNativeFloatModel_ofModel] at h
  rw [show FloatFormat.nativeFormat.toModel = Format.nativeFormat from rfl] at h
  simpa only [NativeFloat.Model.sqrt, unpack_toNativeFloatModel] using h

end FloatLib.Floats.Formats.BinaryInterchange.Model

namespace FloatLib.Floats.ExecFloat.Binary

open Formats.BinaryInterchange

native_width_pair
  /--
Lean binary32 square root agrees with FloatLib square root through the native adapter.
Canonicalization discards only NaN signs and payloads.
-/
  toModel_ofFloat32_sqrt and
  /--
Lean binary64 square root agrees with FloatLib square root through the native adapter,
including signed zeros and exceptional results.
-/
  toModel_ofFloat_sqrt where
theorem nativeLaw (x : NativeFloat) :
    toModel (ofNativeFloat x.sqrt : ConfiguredBinary) =
      Model.canonicalizeModel (Model.sqrt (toModel (ofNativeFloat x : ConfiguredBinary))) := by
  rw [toModel_ofNativeFloat, toModel_ofNativeFloat]
  change Model.ofNativeFloatModel (NativeFloat.Model.sqrt x.toModel) = _
  rw [NativeFloat.Model.sqrt, Model.ofNativeFloatModel_pack]
  have h := (Model.canonicalizeModel_sqrt_eq_model
    (fmt := FloatFormat.nativeFormat) (by decide) (Model.ofNativeFloatModel x.toModel)).symm
  rw [Model.toModel_ofNativeFloatModel] at h
  exact h

native_width_pair
  /--
Configured binary32 square root commutes with export to Lean's native `Float32`, for every
input word. This uses the installed certified software operation.
-/
  toFloat32_sqrt and
  /--
Configured binary64 square root commutes with export to Lean's native `Float`, including
signed zeros, infinities, and NaNs under Lean's canonical representation.
-/
  toFloat_sqrt where
theorem nativeLaw (x : ConfiguredBinary) :
    toNativeFloat (ExecFloat.sqrt x) = (toNativeFloat x).sqrt := by
  apply (show Function.Injective NativeFloat.toModel from
    fun ⟨a⟩ ⟨b⟩ h => congrArg NativeFloat.ofModel h)
  change (toNativeFloat (ExecFloat.sqrt x)).toModel = (toNativeFloat x).toModel.sqrt
  rw [toModel_toNativeFloat_eq, toModel_toNativeFloat_eq]
  rw [← Model.toNativeFloatModel_sqrt]
  exact congrArg Model.toNativeFloatModel (toModel_execFloat_sqrt x)

end FloatLib.Floats.ExecFloat.Binary
