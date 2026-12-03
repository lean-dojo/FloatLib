/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.IEEE754.Native.AddSub
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.LeanModel.MulDiv

/-!
# The fused multiply-add of Lean's floating-point model

On finite operands, FloatLib's fused multiply-add gives the packed word of the fused multiply-add
of Lean's logical model: both add the exact product to the addend and round the sum once
(`fma_eq_ofModel_fma_of_isFinite`). Finite includes both zeros, and the result is unrestricted:
it may be a zero of either sign, a subnormal or an infinity. The statement holds for every IEEE
descriptor.

The finite-operand hypotheses leave out NaNs and infinities, as for addition: FloatLib keeps the
payload of a NaN operand, which Lean's model does not have.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model

open Float.Model.UnpackedFloat

/--
**Lean's fused multiply-add is FloatLib's on finite operands.** For an IEEE descriptor and finite
`x`, `y` and `z`, zeros of both signs included, `fma x y z` is the word that Lean's unpacked
model gets by its fused multiply-add and packing. The result may be zero or infinite.
-/
theorem fma_eq_ofModel_fma_of_isFinite {fmt : FloatFormat} (hfmt : fmt.isIEEE = true)
    (x y z : Model fmt) (hx : (toModel x).isFinite = true) (hy : (toModel y).isFinite = true)
    (hz : (toModel z).isFinite = true) :
    fma x y z =
      ofModel fmt
        (Float.Model.UnpackedFloat.fma (FloatFormat.toModel fmt) (toModel x) (toModel y)
          (toModel z)) := by
  have hfx := (isFinite_toModel hfmt x).symm.trans hx
  have hfy := (isFinite_toModel hfmt y).symm.trans hy
  have hfz := (isFinite_toModel hfmt z).symm.trans hz
  have hnone : chooseNaN3 x y z = none :=
    (chooseNaN3_eq_none_iff x y z).mpr ⟨isNaN_eq_false_of_isFinite_eq_true x hfx,
      isNaN_eq_false_of_isFinite_eq_true y hfy, isNaN_eq_false_of_isFinite_eq_true z hfz⟩
  have hxor (s₁ s₂ : Sign) :
      Bool.xor (modelSignBit s₁) (modelSignBit s₂) = modelSignBit (s₁ * s₂) := by
    cases s₁ <;> cases s₂ <;> rfl
  have hsign (sign : Sign) : modelSign (modelSignBit sign) = sign := by cases sign <;> rfl
  -- The addend alone: rounding its exact value gives it back.
  have haddend {sign : Sign} {mantissa : Nat} {exponent : Int} {hmantissa : 0 < mantissa}
      (hmodel : toModel z = .finite sign mantissa exponent hmantissa) :
      roundDyadic fmt ⟨modelSignBit sign, mantissa, exponent⟩ =
        ofModel fmt (.finite sign mantissa exponent hmantissa) := by
    rw [← hmodel]
    exact round_decoded_eq_ofModel hfmt z (by rw [toDyadic?_ieee_eq_model fmt hfmt z, hmodel]; rfl)
  rw [Proof.fma_eq_spec]
  simp only [Spec.fma, hnone, isInfinite_eq_false_of_isFinite_eq_true x hfx,
    isInfinite_eq_false_of_isFinite_eq_true y hfy, isInfinite_eq_false_of_isFinite_eq_true z hfz,
    Bool.false_or, Bool.false_eq_true, ite_false, toDyadic?_ieee_eq_model fmt hfmt x,
    toDyadic?_ieee_eq_model fmt hfmt y, toDyadic?_ieee_eq_model fmt hfmt z]
  cases hxmodel : toModel x <;> cases hymodel : toModel y <;> cases hzmodel : toModel z <;>
    simp only [hxmodel, hymodel, hzmodel, Float.Model.UnpackedFloat.isFinite,
      Bool.false_eq_true] at hx hy hz
  -- A zero product and a zero addend: the sign of the exact zero sum.
  case zero.zero.zero s₁ s₂ s₃ | zero.finite.zero s₁ s₂ m₂ e₂ hm₂ s₃ |
      finite.zero.zero s₁ m₁ e₁ hm₁ s₂ s₃ =>
    cases s₁ <;> cases s₂ <;> cases s₃ <;>
      simp [unpackedToDyadic?, addDyadic, roundDyadic, hfmt, ieeeRoundDyadic,
        Float.Model.UnpackedFloat.fma, modelSignBit, modelSign,
        show Sign.negative * Sign.positive = Sign.negative from rfl,
        show Sign.positive * Sign.negative = Sign.negative from rfl]
  -- A zero product and a nonzero addend: the addend.
  case zero.zero.finite s₁ s₂ s₃ m₃ e₃ hm₃ | zero.finite.finite s₁ s₂ m₂ e₂ hm₂ s₃ m₃ e₃ hm₃ |
      finite.zero.finite s₁ m₁ e₁ hm₁ s₂ s₃ m₃ e₃ hm₃ =>
    simp only [unpackedToDyadic?, addDyadic, Float.Model.UnpackedFloat.fma]
    rw [Numerics.Dyadic.add_of_left_significand_eq_zero _ _ (by simp)]
    simpa only [hm₃.ne', ite_false] using haddend hzmodel
  -- A nonzero product and a zero addend: the product, rounded once.
  case finite.finite.zero s₁ m₁ e₁ hm₁ s₂ m₂ e₂ hm₂ s₃ =>
    simp only [unpackedToDyadic?, addDyadic, Float.Model.UnpackedFloat.fma]
    rw [Numerics.Dyadic.add_of_right_significand_eq_zero _ _ rfl]
    simp only [(Nat.mul_pos hm₁ hm₂).ne', ite_false, roundDyadic, hfmt, ite_true,
      ieeeRoundDyadic, hxor, hsign]
    rw [roundWithAccuracy_exact_eq_round_of_le_targetExponent _ _ _ _
      (add_le_targetExponent_totalExponent_mul _ hm₁ hm₂
        (le_targetExponent_totalExponent_of_toModel_eq_finite x hxmodel)
        (le_targetExponent_totalExponent_of_toModel_eq_finite y hymodel))]
  -- A nonzero product and a nonzero addend: the exact sum, rounded once.
  case finite.finite.finite s₁ m₁ e₁ hm₁ s₂ m₂ e₂ hm₂ s₃ m₃ e₃ hm₃ =>
    simp only [unpackedToDyadic?, hxor]
    exact round_addDyadic_eq_ofModel_add_finite fmt hfmt (s₁ * s₂) s₃ (m₁ * m₂) m₃ (e₁ + e₂) e₃
      (Nat.mul_pos hm₁ hm₂) hm₃

end FloatLib.Floats.Formats.BinaryInterchange.Model
