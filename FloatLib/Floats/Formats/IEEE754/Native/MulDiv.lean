/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Kernels.Execution.Proof
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.LeanModel.MulDiv
public import FloatLib.Floats.Formats.BinaryInterchange.Configured.NativeDispatch
public import FloatLib.Floats.Formats.BinaryInterchange.Configured.Plan.Instances
public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Text.Representation
public import FloatLib.Floats.Formats.IEEE754.Native.Representation

import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SqrtSemantics
import FloatLib.Floats.Formats.BinaryInterchange.Configured.Rounding.Proof
import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.RoundingSemantics.Value

/-!
# Native multiplication and division

FloatLib's multiplication and division agree with the logical floating-point model that ships with
Lean, on the complete packed word. The operands are finite, signed zeros included, and the result
is unrestricted, so subnormal results, overflow to infinity, `x / 0` and `0 / 0` are all covered.

Each operation needs its own argument. A product rounds one exact dyadic in both models. A
quotient is compared through its value: both results are finite if and only if the exact quotient
stays below the overflow threshold, and then they're the nearest-even rounding of the same real,
with the same sign. Otherwise both are the infinity of the quotient's sign. These model
equalities don't verify the machine instructions that compiled native code runs.

As in `Native.AddSub`, the configured operations are the first-order binary32 and binary64
instances of `Configured.NativeDispatch`, the ones a client that imports `Configured` elaborates,
so `rw` and `simp` apply the bridges to client terms in either direction.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model

open Float.Model.UnpackedFloat
open FloatLib.Floats.Formats.Flocq (nearestEven)

/-- The sign bit of a product is the exclusive or of the operand sign bits. -/
private theorem modelSign_xor (s₁ s₂ : Sign) :
    modelSign (Bool.xor (modelSignBit s₁) (modelSignBit s₂)) = s₁ * s₂ := by
  cases s₁ <;> cases s₂ <;> rfl

/-- Under a conventional IEEE descriptor, the signed zero is Lean's packed zero. -/
private theorem zero_eq_ofModel_zero {fmt : FloatFormat} (hfmt : fmt.isIEEE = true)
    (sign : Bool) : zero fmt sign = ofModel fmt (.zero (modelSign sign)) := by
  cases sign
  · simp [zero, posZero_eq_ofModel_zero]
  · simp [zero, FloatFormat.supportsSignedZero_eq_true_of_isIEEE fmt hfmt,
      negZero_eq_ofModel_zero]

/--
For finite operands, including signed zeros, dispatched multiplication gives the word that Lean's
unpacked model gets by multiplying and packing. The result may underflow or overflow to infinity.
-/
theorem mul_eq_ofModel_mul_of_isFinite {fmt : FloatFormat} (hfmt : fmt.isIEEE = true)
    (x y : Model fmt) (hx : (toModel x).isFinite = true)
    (hy : (toModel y).isFinite = true) :
    mul x y =
      ofModel fmt
        (Float.Model.UnpackedFloat.mul (FloatFormat.toModel fmt) (toModel x) (toModel y)) := by
  have hxle := @le_targetExponent_totalExponent_of_toModel_eq_finite fmt x
  have hyle := @le_targetExponent_totalExponent_of_toModel_eq_finite fmt y
  rw [Proof.mul_eq_spec, Spec.mul, toDyadic?_ieee_eq_model fmt hfmt x,
    toDyadic?_ieee_eq_model fmt hfmt y]
  cases hxmodel : toModel x <;> cases hymodel : toModel y <;>
    simp only [hxmodel, hymodel, Float.Model.UnpackedFloat.isFinite,
      Bool.false_eq_true] at hx hy
  case zero.zero s₁ s₂ =>
    simp [unpackedToDyadic?, Float.Model.UnpackedFloat.mul, zero_eq_ofModel_zero hfmt,
      modelSign_xor]
  case zero.finite s₁ s₂ m₂ e₂ hm₂ =>
    simp [unpackedToDyadic?, Float.Model.UnpackedFloat.mul, zero_eq_ofModel_zero hfmt,
      modelSign_xor]
  case finite.zero s₁ m₁ e₁ hm₁ s₂ =>
    simp [unpackedToDyadic?, Float.Model.UnpackedFloat.mul, zero_eq_ofModel_zero hfmt,
      modelSign_xor]
  case finite.finite s₁ m₁ e₁ hm₁ s₂ m₂ e₂ hm₂ =>
    simp only [unpackedToDyadic?, Float.Model.UnpackedFloat.mul, roundDyadic, hfmt, ite_true,
      ieeeRoundDyadic, modelSign_xor]
    rw [roundWithAccuracy_exact_eq_round_of_le_targetExponent _ _ _ _
      (add_le_targetExponent_totalExponent_mul _ hm₁ hm₂ (hxle hxmodel) (hyle hymodel))]
    simp [hm₁.ne', hm₂.ne']

/-- The sign bit of a quotient is the exclusive or of the operand sign bits. -/
private theorem modelSign_xor_div (s₁ s₂ : Sign) :
    modelSign (Bool.xor (modelSignBit s₁) (modelSignBit s₂)) = s₁ / s₂ := by
  cases s₁ <;> cases s₂ <;> rfl

/-- Under a conventional IEEE descriptor, the invalid-operation result is Lean's packed NaN. -/
private theorem invalidResult_eq_ofModel_notANumber {fmt : FloatFormat}
    (hfmt : fmt.isIEEE = true) : invalidResult fmt = ofModel fmt .notANumber := by
  rw [invalidResult_eq_canonicalNaN_of_isIEEE fmt hfmt, canonicalNaN_eq_ofModel_notANumber]

/-- Under a conventional IEEE descriptor, the overflow result is Lean's packed infinity. -/
private theorem nativeOverflow_eq_ofModel_infinity {fmt : FloatFormat} (hfmt : fmt.isIEEE = true)
    (sign : Bool) : nativeOverflow fmt sign = ofModel fmt (.infinity (modelSign sign)) := by
  cases sign <;> simp [nativeOverflow_eq_signedInf_of_isIEEE fmt hfmt, posInf_eq_ofModel_infinity,
    negInf_eq_ofModel_infinity]

/-- Packing a finite unpacked value keeps its sign, also when it overflows to infinity. -/
private theorem signBit_ofModel_finite (fmt : FloatFormat) (sign : Sign) (mantissa : Nat)
    (exponent : Int) (hm : 0 < mantissa) :
    signBit (ofModel fmt (.finite sign mantissa exponent hm)) = modelSignBit sign := by
  rw [← modelSignBit_ofBitVec_unpackSign]
  unfold toModelBits ofModel ofModelBits Float.Model.UnpackedFloat.pack packedInfinity
  dsimp only
  split_ifs <;> rw [unpackSign_packComponents] <;> cases sign <;> rfl

/-- Lean's rounding with accuracy keeps the requested sign through packing. -/
private theorem signBit_ofModel_roundWithAccuracy (fmt : FloatFormat) (sign : Sign)
    (mantissa : Nat) (exponent : Int) (accuracy : Accuracy) :
    signBit (ofModel fmt (Float.Model.UnpackedFloat.roundWithAccuracy (FloatFormat.toModel fmt)
      sign mantissa exponent accuracy)) = modelSignBit sign := by
  rw [roundWithAccuracy_eq_finishRoundedMantissa]
  unfold finishRoundedMantissa
  dsimp only
  split
  · exact signBit_ofModel_zero fmt sign
  · exact signBit_ofModel_finite fmt sign _ _ _

/-- A packed rounding with accuracy that is not finite is the infinity of the requested sign. -/
private theorem ofModel_roundWithAccuracy_eq_infinity {fmt : FloatFormat}
    (hfmt : fmt.isIEEE = true) (sign : Sign) (mantissa : Nat) (exponent : Int)
    (accuracy : Accuracy)
    (h : isFinite (ofModel fmt (Float.Model.UnpackedFloat.roundWithAccuracy
      (FloatFormat.toModel fmt) sign mantissa exponent accuracy)) = false) :
    ofModel fmt (Float.Model.UnpackedFloat.roundWithAccuracy (FloatFormat.toModel fmt)
      sign mantissa exponent accuracy) = ofModel fmt (.infinity sign) := by
  rw [roundWithAccuracy_eq_finishRoundedMantissa] at h ⊢
  unfold finishRoundedMantissa at h ⊢
  dsimp only at h ⊢
  split at h
  · simp [isFinite_ofModel_zero fmt hfmt] at h
  · rename_i hzero
    simp only [hzero, ↓reduceDIte]
    exact ofModel_finite_eq_ofModel_infinity_of_isFinite_eq_false fmt hfmt _ _ _ _ h

/--
For finite nonzero operands, FloatLib's scaled-rational quotient is the word Lean's unpacked
division packs, for significands and exponents of any size: both round the exact quotient once,
to a subnormal or to an infinity too.
-/
theorem roundRatScaled_eq_ofModel_div {fmt : FloatFormat} (hfmt : fmt.isIEEE = true)
    (s₁ s₂ : Sign) (m₁ m₂ : Nat) (e₁ e₂ : Int) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    roundRatScaled fmt (Bool.xor (modelSignBit s₁) (modelSignBit s₂)) m₁ m₂ (e₁ - e₂) =
      ofModel fmt (Float.Model.UnpackedFloat.div (FloatFormat.toModel fmt)
        (.finite s₁ m₁ e₁ hm₁) (.finite s₂ m₂ e₂ hm₂)) := by
  have hden : m₂ ≠ 0 := hm₂.ne'
  have hr : signedScaledRatToReal (Bool.xor (modelSignBit s₁) (modelSignBit s₂)) m₁ m₂
      (e₁ - e₂) =
      unpackedToReal (.finite s₁ m₁ e₁ hm₁) / unpackedToReal (.finite s₂ m₂ e₂ hm₂) :=
    signedScaledRatToReal_eq_div_toReal ⟨modelSignBit s₁, m₁, e₁⟩ ⟨modelSignBit s₂, m₂, e₂⟩
  let target := min (e₁ - e₂) ((FloatFormat.toModel fmt).targetExponent
    (Float.Model.totalExponent m₁ e₁ - Float.Model.totalExponent m₂ e₂))
  let numerator := m₁ <<< (e₁ - e₂ - target).toNat
  have hL : ofModel fmt (Float.Model.UnpackedFloat.div (FloatFormat.toModel fmt)
      (.finite s₁ m₁ e₁ hm₁) (.finite s₂ m₂ e₂ hm₂)) =
      ofModel fmt (Float.Model.UnpackedFloat.roundWithAccuracy (FloatFormat.toModel fmt)
        (s₁ / s₂) (numerator / m₂) target (accuracyOfFraction (numerator % m₂) m₂)) := rfl
  have haccuracy : AccuracyRepresents (numerator / m₂) (accuracyOfFraction (numerator % m₂) m₂)
      ((numerator : ℝ) / m₂) := accuracyRepresents_accuracyOfFraction numerator m₂ hden
  have hle : target ≤ (FloatFormat.toModel fmt).targetExponent
      (Float.Model.totalExponent (numerator / m₂) target) :=
    divCore_exponent_le_targetExponent (FloatFormat.toModel fmt) e₁ e₂ hm₁ hm₂
  have hvalue : |unpackedToReal (.finite s₁ m₁ e₁ hm₁) / unpackedToReal (.finite s₂ m₂ e₂ hm₂)| =
      (numerator : ℝ) / m₂ * bpow target := by
    rw [unpackedToReal_div_eq_shifted_quotient s₁ s₂ m₁ m₂ e₁ e₂ target hm₁ hm₂
      (min_le_left _ _), abs_mul, abs_of_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _)
        (Nat.cast_nonneg _)) (bpow_nonneg target))]
    split <;> simp [numerator]
  have hrealL : isFinite (ofModel fmt (Float.Model.UnpackedFloat.div (FloatFormat.toModel fmt)
      (.finite s₁ m₁ e₁ hm₁) (.finite s₂ m₂ e₂ hm₂))) = true →
      toReal (ofModel fmt (Float.Model.UnpackedFloat.div (FloatFormat.toModel fmt)
        (.finite s₁ m₁ e₁ hm₁) (.finite s₂ m₂ e₂ hm₂))) =
        roundAt fmt (signedScaledRatToReal (Bool.xor (modelSignBit s₁) (modelSignBit s₂))
          m₁ m₂ (e₁ - e₂)) := fun h => by
    rw [hr]
    exact toReal_ofModel_div_finite_eq_roundAt fmt hfmt s₁ s₂ m₁ m₂ e₁ e₂ hm₁ hm₂ h
  have hrealF := toReal_roundRatScaled_eq_roundAt fmt
    (Bool.xor (modelSignBit s₁) (modelSignBit s₂)) m₁ m₂ (e₁ - e₂) hfmt
  have hsignF : signBit (roundRatScaled fmt (Bool.xor (modelSignBit s₁) (modelSignBit s₂)) m₁ m₂
      (e₁ - e₂)) = Bool.xor (modelSignBit s₁) (modelSignBit s₂) := by
    rw [roundRatScaled, dite_eq_left_of_eq_true (eq_true hfmt)]
    exact signBit_ieeeRoundRatScaled hfmt _ m₁ m₂ (e₁ - e₂) hden
  have hsignL : signBit (ofModel fmt (Float.Model.UnpackedFloat.div (FloatFormat.toModel fmt)
      (.finite s₁ m₁ e₁ hm₁) (.finite s₂ m₂ e₂ hm₂))) =
      Bool.xor (modelSignBit s₁) (modelSignBit s₂) := by
    rw [hL, signBit_ofModel_roundWithAccuracy]
    cases s₁ <;> cases s₂ <;> rfl
  have hfiniteF : isFinite (ofModel fmt (Float.Model.UnpackedFloat.div (FloatFormat.toModel fmt)
      (.finite s₁ m₁ e₁ hm₁) (.finite s₂ m₂ e₂ hm₂))) = true →
      isFinite (roundRatScaled fmt (Bool.xor (modelSignBit s₁) (modelSignBit s₂)) m₁ m₂
        (e₁ - e₂)) = true := fun hL => by
    have hbound := abs_toReal_le_posMaxFinite_of_isFinite _ hL
    rw [hrealL hL] at hbound
    rcases roundRatScaled_isFinite_or hfmt (Bool.xor (modelSignBit s₁) (modelSignBit s₂))
      m₁ m₂ (e₁ - e₂) hden with hF | ⟨-, hbig⟩
    · exact hF
    · linarith [toReal_posMaxFinite_lt_bpow fmt]
  by_cases hlt : |signedScaledRatToReal (Bool.xor (modelSignBit s₁) (modelSignBit s₂)) m₁ m₂
      (e₁ - e₂)| < bpow (fmt.maxNormalExponent + 1) -
        bpow (fmt.maxNormalExponent - fmt.fracWidth - 1)
  · have hLfin : isFinite (ofModel fmt (Float.Model.UnpackedFloat.div (FloatFormat.toModel fmt)
        (.finite s₁ m₁ e₁ hm₁) (.finite s₂ m₂ e₂ hm₂))) = true := by
      rw [hL]
      apply isFinite_ofModel_roundWithAccuracy_of_lt_overflow fmt hfmt _ _ _ _ _ haccuracy hle
      rw [hr, hvalue, FloatFormat.maxNormalExponent_eq_ieee fmt hfmt] at hlt
      exact hlt
    have hF := hfiniteF hLfin
    exact eq_of_toReal_eq hF hLfin (by rw [hrealF hF, hrealL hLfin])
      (fun _ => by rw [hsignF, hsignL])
  · have hF := roundRatScaled_eq_nativeOverflow_of_le hfmt
      (Bool.xor (modelSignBit s₁) (modelSignBit s₂)) m₁ m₂ (e₁ - e₂) hden (le_of_not_gt hlt)
    have hLinf : isFinite (ofModel fmt (Float.Model.UnpackedFloat.div (FloatFormat.toModel fmt)
        (.finite s₁ m₁ e₁ hm₁) (.finite s₂ m₂ e₂ hm₂))) = false := by
      by_contra hfin
      rw [Bool.not_eq_false] at hfin
      have := hfiniteF hfin
      rw [hF, isFinite_nativeOverflow hfmt] at this
      exact Bool.false_ne_true this
    rw [hL] at hLinf ⊢
    rw [hF, nativeOverflow_eq_ofModel_infinity hfmt, modelSign_xor_div,
      ofModel_roundWithAccuracy_eq_infinity hfmt _ _ _ _ hLinf]

/--
For finite operands, including signed zeros, dispatched division gives the word that Lean's
unpacked model gets by dividing and packing, including `x / 0` and `0 / 0`.
-/
theorem div_eq_ofModel_div_of_isFinite {fmt : FloatFormat} (hfmt : fmt.isIEEE = true)
    (x y : Model fmt) (hx : (toModel x).isFinite = true)
    (hy : (toModel y).isFinite = true) :
    div x y =
      ofModel fmt
        (Float.Model.UnpackedFloat.div (FloatFormat.toModel fmt) (toModel x) (toModel y)) := by
  rw [Proof.div_eq_spec, Spec.div, toDyadic?_ieee_eq_model fmt hfmt x,
    toDyadic?_ieee_eq_model fmt hfmt y]
  cases hxmodel : toModel x <;> cases hymodel : toModel y <;>
    simp only [hxmodel, hymodel, Float.Model.UnpackedFloat.isFinite,
      Bool.false_eq_true] at hx hy
  case zero.zero s₁ s₂ =>
    simp [unpackedToDyadic?, Float.Model.UnpackedFloat.div,
      invalidResult_eq_ofModel_notANumber hfmt]
  case zero.finite s₁ s₂ m₂ e₂ hm₂ =>
    simp [unpackedToDyadic?, Float.Model.UnpackedFloat.div, hm₂.ne', zero_eq_ofModel_zero hfmt,
      modelSign_xor_div]
  case finite.zero s₁ m₁ e₁ hm₁ s₂ =>
    simp [unpackedToDyadic?, Float.Model.UnpackedFloat.div, hm₁.ne',
      nativeOverflow_eq_ofModel_infinity hfmt, modelSign_xor_div]
  case finite.finite s₁ m₁ e₁ hm₁ s₂ m₂ e₂ hm₂ =>
    simp only [unpackedToDyadic?, hm₁.ne', hm₂.ne', beq_iff_eq, ite_false]
    exact roundRatScaled_eq_ofModel_div hfmt s₁ s₂ m₁ m₂ e₁ e₂ hm₁ hm₂

end FloatLib.Floats.Formats.BinaryInterchange.Model

namespace FloatLib.Floats.ExecFloat.Binary

open Formats.BinaryInterchange

/-- Native binary32 multiplication commutes with the import adapter on finite inputs. -/
theorem toModel_ofFloat32_mul_of_isFinite (x y : Float32)
    (hx : x.isFinite = true) (hy : y.isFinite = true) :
    toModel (ofFloat32 (x * y) : Binary32) =
      Model.mul (toModel (ofFloat32 x : Binary32)) (toModel (ofFloat32 y : Binary32)) := by
  rw [toModel_ofFloat32, toModel_ofFloat32, toModel_ofFloat32]
  change Model.ofFloat32Model (Float32.Model.mul x.toModel y.toModel) = _
  rw [Float32.Model.mul, Model.ofFloat32Model_pack]
  have h := Model.mul_eq_ofModel_mul_of_isFinite (fmt := FloatFormat.binary32)
    (by decide) (Model.ofFloat32Model x.toModel) (Model.ofFloat32Model y.toModel)
    (isFinite_toModel_ofFloat32Model hx) (isFinite_toModel_ofFloat32Model hy)
  rw [Model.toModel_ofFloat32Model, Model.toModel_ofFloat32Model] at h
  exact h.symm

/-- Native binary32 division commutes with the import adapter on finite inputs. -/
theorem toModel_ofFloat32_div_of_isFinite (x y : Float32)
    (hx : x.isFinite = true) (hy : y.isFinite = true) :
    toModel (ofFloat32 (x / y) : Binary32) =
      Model.div (toModel (ofFloat32 x : Binary32)) (toModel (ofFloat32 y : Binary32)) := by
  rw [toModel_ofFloat32, toModel_ofFloat32, toModel_ofFloat32]
  change Model.ofFloat32Model (Float32.Model.div x.toModel y.toModel) = _
  rw [Float32.Model.div, Model.ofFloat32Model_pack]
  have h := Model.div_eq_ofModel_div_of_isFinite (fmt := FloatFormat.binary32)
    (by decide) (Model.ofFloat32Model x.toModel) (Model.ofFloat32Model y.toModel)
    (isFinite_toModel_ofFloat32Model hx) (isFinite_toModel_ofFloat32Model hy)
  rw [Model.toModel_ofFloat32Model, Model.toModel_ofFloat32Model] at h
  exact h.symm

/-- Native binary64 multiplication commutes with the import adapter on finite inputs. -/
theorem toModel_ofFloat_mul_of_isFinite (x y : Float)
    (hx : x.isFinite = true) (hy : y.isFinite = true) :
    toModel (ofFloat (x * y) : Binary64) =
      Model.mul (toModel (ofFloat x : Binary64)) (toModel (ofFloat y : Binary64)) := by
  rw [toModel_ofFloat, toModel_ofFloat, toModel_ofFloat]
  change Model.ofFloatModel (Float.Model.mul x.toModel y.toModel) = _
  rw [Float.Model.mul, Model.ofFloatModel_pack]
  have h := Model.mul_eq_ofModel_mul_of_isFinite (fmt := FloatFormat.binary64)
    (by decide) (Model.ofFloatModel x.toModel) (Model.ofFloatModel y.toModel)
    (isFinite_toModel_ofFloatModel hx) (isFinite_toModel_ofFloatModel hy)
  rw [Model.toModel_ofFloatModel, Model.toModel_ofFloatModel] at h
  exact h.symm

/-- Native binary64 division commutes with the import adapter on finite inputs. -/
theorem toModel_ofFloat_div_of_isFinite (x y : Float)
    (hx : x.isFinite = true) (hy : y.isFinite = true) :
    toModel (ofFloat (x / y) : Binary64) =
      Model.div (toModel (ofFloat x : Binary64)) (toModel (ofFloat y : Binary64)) := by
  rw [toModel_ofFloat, toModel_ofFloat, toModel_ofFloat]
  change Model.ofFloatModel (Float.Model.div x.toModel y.toModel) = _
  rw [Float.Model.div, Model.ofFloatModel_pack]
  have h := Model.div_eq_ofModel_div_of_isFinite (fmt := FloatFormat.binary64)
    (by decide) (Model.ofFloatModel x.toModel) (Model.ofFloatModel y.toModel)
    (isFinite_toModel_ofFloatModel hx) (isFinite_toModel_ofFloatModel hy)
  rw [Model.toModel_ofFloatModel, Model.toModel_ofFloatModel] at h
  exact h.symm

/-- Importing a native binary32 product equals multiplying the imports with certified software. -/
theorem ofFloat32_mul_of_isFinite (x y : Float32)
    (hx : x.isFinite = true) (hy : y.isFinite = true) :
    (ofFloat32 (x * y) : Binary32) = ofFloat32 x * ofFloat32 y := by
  apply Configured.Family.toModel_injective
  change toModel (ofFloat32 (x * y) : Binary32) = toModel (ofFloat32 x * ofFloat32 y : Binary32)
  rw [toModel_ofFloat32_mul_of_isFinite x y hx hy]
  simp only [toModel_hMul]

/-- Importing a native binary32 quotient equals dividing the imports with certified software. -/
theorem ofFloat32_div_of_isFinite (x y : Float32)
    (hx : x.isFinite = true) (hy : y.isFinite = true) :
    (ofFloat32 (x / y) : Binary32) = ofFloat32 x / ofFloat32 y := by
  apply Configured.Family.toModel_injective
  change toModel (ofFloat32 (x / y) : Binary32) = toModel (ofFloat32 x / ofFloat32 y : Binary32)
  rw [toModel_ofFloat32_div_of_isFinite x y hx hy]
  simp only [toModel_hDiv]

/-- Importing a native binary64 product equals multiplying the imports with certified software. -/
theorem ofFloat_mul_of_isFinite (x y : Float)
    (hx : x.isFinite = true) (hy : y.isFinite = true) :
    (ofFloat (x * y) : Binary64) = ofFloat x * ofFloat y := by
  apply Configured.Family.toModel_injective
  change toModel (ofFloat (x * y) : Binary64) = toModel (ofFloat x * ofFloat y : Binary64)
  rw [toModel_ofFloat_mul_of_isFinite x y hx hy]
  simp only [toModel_hMul]

/-- Importing a native binary64 quotient equals dividing the imports with certified software. -/
theorem ofFloat_div_of_isFinite (x y : Float)
    (hx : x.isFinite = true) (hy : y.isFinite = true) :
    (ofFloat (x / y) : Binary64) = ofFloat x / ofFloat y := by
  apply Configured.Family.toModel_injective
  change toModel (ofFloat (x / y) : Binary64) = toModel (ofFloat x / ofFloat y : Binary64)
  rw [toModel_ofFloat_div_of_isFinite x y hx hy]
  simp only [toModel_hDiv]

end FloatLib.Floats.ExecFloat.Binary
