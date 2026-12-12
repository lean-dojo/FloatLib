/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.ExecFloat.Backends.Compiled.Generic.Kernel.Proof
public import FloatLib.Kernels.FixedWord.LimbRound.Proof -- shake: keep (public reexport)

import FloatLib.Floats.ExecFloat.Backends.Compiled.Word.Small.Core.Proof
import FloatLib.Floats.ExecFloat.Backends.Compiled.Word.TwoWordMul.Proof
import Mathlib.Tactic.Positivity.Finset

/-!
# Native-storage finite arithmetic for binary64

Native binary64 field decoding agrees with the generic finite decoder, and accepted two-limb
products agree with exact nearest-even rounding. The public value is `Model FloatFormat.binary64`.

A binary64 normal product needs at most 106 bits. `mulNormalLimb_refines` specializes the shared
two-word multiplication theorem. `roundScaled_refines` instead starts with a supplied magnitude;
the fused multiply-add proof uses it after combining the operands. `mulFinite_eq` relates the
finite multiplication kernel to the generic product. NaN and infinity handling stays in the
dispatchers. This file also relates addition, division and fused multiply-add on decoded finite
components to the generic kernels. The word-level adapters are proved in `Full.Addition.Proof`,
`Full.Division.Proof` and `Full.Fma.Proof`.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model.NativeBinary64

open FloatLib.Numerics.FixedWord

/-- Repacking the stored word returns the value. -/
@[simp] theorem ofUInt64_toUInt64 (x : Value) :
    ofUInt64 (toUInt64 x) = x :=
  Model.ofBits_toBits x

/-- Unpacking a freshly packed word returns the word. -/
@[simp] theorem toUInt64_ofUInt64 (bits : UInt64) :
    toUInt64 (ofUInt64 bits) = bits :=
  rfl

/-- Packing natural-number fields through native words agrees with the binary64 model. -/
theorem packFieldsWord_eq_ofNat
    (sign : Bool) (exponent fraction : Nat) :
    ofUInt64
        (packFieldsWord sign (UInt64.ofNat exponent)
          (UInt64.ofNat fraction)) =
      Model.ofFields FloatFormat.binary64 sign exponent fraction := by
  have hword :
      toUInt64
          (Model.ofFields FloatFormat.binary64 sign exponent fraction) =
        packFieldsWord sign (UInt64.ofNat exponent)
          (UInt64.ofNat fraction) := by
    apply UInt64.toBitVec_inj.1
    cases sign <;> rfl
  rw [← hword]
  exact ofUInt64_toUInt64 _

/-- Word negation is the model sign flip. -/
@[simp] theorem negate_eq (x : Value) :
    negate x = Model.neg x :=
  (Model.neg_eq_toggleSign_of_supportsSignedZero x (by decide)).symm

/-- Negation is an involution on binary64 words. -/
theorem negate_negate (x : Value) :
    negate (negate x) = x :=
  Model.toggleSign_toggleSign x

/-- Native and generic binary64 exponent extraction have the same natural-number value. -/
theorem expField_toNat (x : Value) :
    (expField (toUInt64 x)).toNat = Model.expField x := by
  rfl

/-- Native and generic binary64 fraction extraction have the same natural-number value. -/
theorem fracField_toNat (x : Value) :
    (fracField (toUInt64 x)).toNat = Model.fracField x := by
  rfl

/-- Native and generic binary64 sign extraction agree. -/
theorem signBit_eq (x : Value) :
    signBit (toUInt64 x) = Model.signBit x := by
  unfold signBit toUInt64 Model.signBit
  change
    ((UInt64.ofBitVec x.bits &&& 0x8000000000000000) != 0) =
      (((show BitVec 64 from x.bits) &&&
        (0x8000000000000000 : UInt64).toBitVec) != 0)
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne]
  constructor
  · intro hNative hGeneric
    apply hNative
    apply UInt64.toBitVec_inj.mp
    simpa using hGeneric
  · intro hGeneric hNative
    apply hGeneric
    have h := congrArg UInt64.toBitVec hNative
    simpa using h

/-- The binary64 fraction field is 52 bits wide. -/
theorem binary64_fracWidth :
    FloatFormat.binary64.fracWidth = 52 := by
  decide

private theorem binary64_expAllOnesNat :
    FloatFormat.expAllOnesNat FloatFormat.binary64 = 2047 := by
  decide

/-- A decoded binary64 fraction fits in its 52-bit field. -/
theorem fracField_lt (x : Value) :
    (fracField (toUInt64 x)).toNat < 2 ^ 52 := by
  change Model.fracField x < 2 ^ 52
  simpa only [show FloatFormat.binary64.fracWidth = 52 by decide] using
    Model.fracField_lt_pow2 x

/-- A decoded binary64 exponent fits in its 11-bit field. -/
theorem expField_lt (x : Value) :
    (expField (toUInt64 x)).toNat < 2 ^ 11 := by
  change Model.expField x < 2 ^ 11
  simpa only [show FloatFormat.binary64.expWidth = 11 by decide] using
    Model.expField_lt_pow2 x

/-- A native exponent test against a constant word is the test on the generic exponent field. -/
theorem expField_eq_iff (x : Value) (value : UInt64) :
    expField (toUInt64 x) = value ↔ Model.expField x = value.toNat := by
  rw [← expField_toNat x, UInt64.toNat_inj]

/-- A nonzero, nonexceptional native exponent is in the binary64 normal range. -/
theorem normalExponent_bounds (x : Value)
    (hnonzero : expField (toUInt64 x) ≠ 0)
    (hnotAllOnes : expField (toUInt64 x) ≠ 0x7ff) :
    0 < (expField (toUInt64 x)).toNat ∧
      (expField (toUInt64 x)).toNat < 2047 := by
  have hnonzeroModel : Model.expField x ≠ 0 := fun h => hnonzero ((expField_eq_iff x 0).mpr h)
  have hnotAllOnesModel :
      Model.expField x ≠ FloatFormat.binary64.expAllOnesNat := by
    rw [binary64_expAllOnesNat]
    exact fun h => hnotAllOnes ((expField_eq_iff x 0x7ff).mpr h)
  have hbounds :=
    Model.expField_interior_bounds x hnonzeroModel hnotAllOnesModel
  simpa only [← expField_toNat x, binary64_expAllOnesNat] using hbounds

/-- Interpret normal binary64 finite-kernel components as their exact dyadic value. -/
theorem normalComponents_toDyadic
    (sign : Bool) (exponent mantissa : Nat)
    (hexponent : exponent ≠ 0) (hmantissa : mantissa ≠ 0) :
    FiniteKernel.Components.toDyadic FloatFormat.binary64 {
        sign
        exponent
        mantissa } =
      { negative := sign
        significand := mantissa
        exponent := Int.ofNat exponent - 1075 } := by
  simp only [FiniteKernel.Components.toDyadic, beq_iff_eq, hmantissa, ↓reduceIte,
    FiniteKernel.dyadicExponent, hexponent, Int.ofNat_eq_natCast, FloatFormat.binary64,
    Nat.cast_ofNat, Numerics.Dyadic.mk.injEq, true_and]
  omega

/-- Normalize the scale used by binary64 product-round kernels. -/
theorem round_scale_exponent (exponent : Nat) :
    Int.ofNat (exponent + 1073) -
        Int.ofNat
          (2 * FloatFormat.ieeeSubnormalAlignExp FloatFormat.binary64) =
      Int.ofNat exponent - 1075 := by
  change
    Int.ofNat (exponent + 1073) - Int.ofNat (2 * 1074) =
      Int.ofNat exponent - 1075
  simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat]
  omega

/-- Natural-number view of the decoded finite binary64 significand. -/
theorem finiteMantissa_toNat
    (exponent fraction : UInt64) (hfraction : fraction.toNat < 2 ^ 52) :
    (finiteMantissa exponent fraction).toNat =
      if exponent = 0 then fraction.toNat
      else Model.pow2 52 + fraction.toNat := by
  by_cases hexponent : exponent = 0
  · simp [finiteMantissa, hexponent]
  · simp only [finiteMantissa, beq_iff_eq, hexponent, ite_false, UInt64.toNat_or]
    rw [show (0x0010000000000000 : UInt64).toNat = 2 ^ 52 by decide]
    rw [Nat.or_two_pow_eq_add_of_lt hfraction]
    rw [Model.pow2_eq_two_pow, Nat.add_comm]

/-- Every decoded normal binary64 significand has exactly 53 significant bits. -/
theorem finiteMantissa_bounds
    (exponent fraction : UInt64) (hexponent : exponent ≠ 0)
    (hfraction : fraction.toNat < 2 ^ 52) :
    2 ^ 52 ≤ (finiteMantissa exponent fraction).toNat ∧
      (finiteMantissa exponent fraction).toNat < 2 ^ 53 := by
  rw [finiteMantissa_toNat exponent fraction hfraction]
  simp only [ite_eq_right hexponent, Model.pow2_eq_two_pow]
  omega

/--
A binary64 value whose exponent field is neither zero nor all ones has a normal exponent field and
a 53-bit significand.
-/
theorem normalOperand_bounds (x : Value)
    (hzero : expField (toUInt64 x) ≠ 0) (hexceptional : expField (toUInt64 x) ≠ 0x7ff) :
    (0 < (expField (toUInt64 x)).toNat ∧ (expField (toUInt64 x)).toNat < 2047) ∧
      (2 ^ 52 ≤ (finiteMantissa (expField (toUInt64 x)) (fracField (toUInt64 x))).toNat ∧
        (finiteMantissa (expField (toUInt64 x)) (fracField (toUInt64 x))).toNat < 2 ^ 53) :=
  ⟨normalExponent_bounds x hzero hexceptional, finiteMantissa_bounds _ _ hzero (fracField_lt x)⟩

/-- Every decoded binary64 significand, normal or subnormal, has at most 53 significant bits. -/
theorem finiteMantissa_lt
    (exponent fraction : UInt64) (hfraction : fraction.toNat < 2 ^ 52) :
    (finiteMantissa exponent fraction).toNat < 2 ^ 53 := by
  rw [finiteMantissa_toNat exponent fraction hfraction]
  split
  · omega
  · rw [Model.pow2_eq_two_pow]
    omega

/-- Every finite binary64 exponent field decodes to a scale of at most 2045. -/
theorem finiteScale_le
    (exponent : UInt64) (hexponent : exponent.toNat < 2 ^ 11) (hfinite : exponent ≠ 0x7ff) :
    (finiteScale exponent).toNat ≤ 2045 := by
  rw [finiteScale_toNat]
  split
  · omega
  · have hnot2047 : exponent.toNat ≠ 2047 := fun h =>
      hfinite (UInt64.toNat_inj.mp (by simpa using h))
    norm_num at hexponent
    omega

/--
A native binary64 value without an all-ones exponent decodes to its sign, exponent field and
significand. Callers that have ruled out that exponent can use these components in place of the
optional decoder.
-/
theorem decode_of_finiteExponent (x : Value)
    (hfinite : expField (toUInt64 x) ≠ 0x7ff) :
    decode? x =
      some {
        sign := signBit (toUInt64 x)
        exponent := (expField (toUInt64 x)).toNat
        mantissa :=
          (finiteMantissa (expField (toUInt64 x))
            (fracField (toUInt64 x))).toNat } := by
  unfold decode?
  simp [hfinite]

/--
Every result of `roundScaled?` is the generic binary64 product rounding of the same magnitude at
the same scale.

The leading-bit range, which bounds the magnitude by `2 ^ 116`, also admits the exact sums of fused
multiply-add, whose leading bit can sit above that of a 106-bit significand product.
-/
theorem roundScaled_refines
    (sign : Bool) (scale : UInt64)
    (product : FloatLib.Numerics.FixedWord.UInt128) (leading : UInt64)
    (hscaleBound : scale.toNat < 2 ^ 32)
    (hleading : leading.toNat = product.toNat.log2)
    (hleadingRange : 53 ≤ leading.toNat ∧ leading.toNat ≤ 115)
    (result : Value)
    (hresult :
      roundScaled? sign scale product leading = some result) :
    result =
      FiniteProductRound.round FloatFormat.binary64 sign product.toNat
        scale.toNat := by
  have hproductNe : product.toNat ≠ 0 := by
    intro hzero
    rw [hzero, Nat.log2_zero] at hleading
    omega
  unfold roundScaled? roundScaledWord? at hresult
  simp only [apply_ite (Option.map ofUInt64), Option.map_none, Option.map_some,
    packFieldsWord_eq_ofNat] at hresult
  let position := leading + scale
  have hposition :
      position.toNat = product.toNat.log2 + scale.toNat := by
    unfold position
    rw [UInt64.toNat_add, hleading]
    apply Nat.mod_eq_of_lt
    omega
  by_cases hsubnormal : position < 1126
  · simp [position, hsubnormal] at hresult
  change
    ¬leading + scale < 1126 at hsubnormal
  let rounded := product.roundShiftRightEven (leading - 52).toNat
  let carry := rounded == 0x0020000000000000
  let normalizedPosition := if carry then position + 1 else position
  by_cases hoverflow : 3171 < normalizedPosition
  · have hprocessed := hresult
    simp only [hsubnormal, ↓reduceIte, beq_iff_eq, Option.ite_none_left_eq_some, UInt64.not_lt,
      Option.some.injEq] at hprocessed
    have hle : normalizedPosition ≤ (3171 : UInt64) := by
      simpa [normalizedPosition, carry, rounded, position] using
        hprocessed.1
    have hleNat := UInt64.le_iff_toNat_le.mp hle
    have hltNat := UInt64.lt_iff_toNat_lt.mp hoverflow
    omega
  have hprocessed := hresult
  simp only [hsubnormal, ↓reduceIte, beq_iff_eq, Option.ite_none_left_eq_some, UInt64.not_lt,
    Option.some.injEq] at hprocessed
  have hresultEq :
      ofFields FloatFormat.binary64 sign
          (normalizedPosition.toNat - 1125)
          ((if carry then (0x0010000000000000 : UInt64) else rounded).toNat -
            0x0010000000000000) =
        result := by
    simpa [position, rounded, carry, normalizedPosition] using
      hprocessed.2
  have hresultValue :
      result =
        ofFields FloatFormat.binary64 sign
          (normalizedPosition.toNat - 1125)
          ((if carry then (0x0010000000000000 : UInt64) else rounded).toNat -
            0x0010000000000000) := by
    exact hresultEq.symm
  rw [hresultValue]
  have hnormal :
      ¬product.toNat.log2 +
          scale.toNat < 1126 := by
    intro h
    apply hsubnormal
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [hposition]
    exact h
  have hleadingWord : (52 : UInt64) ≤ leading := by
    apply UInt64.le_iff_toNat_le.mpr
    change 52 ≤ leading.toNat
    omega
  have hshift :
      (leading - 52).toNat = product.toNat.log2 - 52 := by
    rw [UInt64.toNat_sub_of_le leading 52 hleadingWord]
    change leading.toNat - 52 = product.toNat.log2 - 52
    rw [hleading]
  have hshiftRange :
      1 ≤ (leading - 52).toNat ∧ (leading - 52).toNat ≤ 63 := by
    rw [hshift, ← hleading]
    omega
  have hupper : product.toNat < 2 ^ (leading.toNat + 1) :=
    ((Nat.log2_eq_iff hproductNe).1 hleading.symm).2
  have hquotient :
      (product.toNat >>> (leading - 52).toNat) + 1 < 2 ^ 64 := by
    rw [Nat.shiftRight_eq_div_pow]
    have hbase :
        product.toNat / 2 ^ (leading - 52).toNat < 2 ^ 53 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc
        product.toNat < 2 ^ (leading.toNat + 1) := hupper
        _ = 2 ^ 53 * 2 ^ (leading - 52).toNat := by
          rw [← pow_add, hshift]
          congr 1
          omega
    norm_num at hbase ⊢
    omega
  have hrounded :
      rounded.toNat =
        Numerics.roundShiftRightEven product.toNat (product.toNat.log2 - 52) := by
    unfold rounded
    rw [FloatLib.Numerics.FixedWord.UInt128.roundShiftRightEven_toNat product
      (leading - 52).toNat (by omega) hquotient]
    rw [hshift]
  have hfracLe : 52 ≤ product.toNat.log2 := by
    rw [← hleading]
    omega
  have hpositionAdd :
      (position + 1).toNat = position.toNat + 1 := by
    rw [UInt64.toNat_add]
    change (position.toNat + 1) % 2 ^ 64 = position.toNat + 1
    apply Nat.mod_eq_of_lt
    rw [hposition]
    omega
  have hpow52 : pow2 52 = 0x0010000000000000 := by
    norm_num [pow2_eq_two_pow]
  have hpow53 : pow2 (52 + 1) = 0x0020000000000000 := by
    norm_num [pow2_eq_two_pow]
  have hpow53' : pow2 53 = 0x0020000000000000 := by
    norm_num [pow2_eq_two_pow]
  have hcarry :
      carry = true ↔ rounded.toNat = pow2 (52 + 1) := by
    simp [carry, hpow53, ← UInt64.toNat_inj]
  have hnormalized :
      normalizedPosition.toNat =
        if rounded.toNat = pow2 (52 + 1) then
          product.toNat.log2 +
            scale.toNat + 1
        else
          product.toNat.log2 +
            scale.toNat := by
    by_cases hcarryTrue : carry = true
    · rw [ite_eq_left (hcarry.mp hcarryTrue)]
      simp [normalizedPosition, hcarryTrue, hpositionAdd, hposition]
    · have hcarryFalse : carry = false := Bool.eq_false_of_not_eq_true hcarryTrue
      rw [ite_eq_right (fun h => hcarryTrue (hcarry.mpr h))]
      simp [normalizedPosition, hcarryFalse, hposition]
  have hoverflowGeneric :
      ¬3171 <
        if rounded.toNat = pow2 (52 + 1) then
          product.toNat.log2 +
            scale.toNat + 1
        else
          product.toNat.log2 +
            scale.toNat := by
    rw [← hnormalized]
    intro h
    apply hoverflow
    apply UInt64.lt_iff_toNat_lt.mpr
    simpa using h
  unfold FiniteProductRound.round
  simp only [beq_iff_eq, hproductNe, ite_false]
  rw [show FloatFormat.binary64.bias + 2 * FloatFormat.binary64.fracWidth - 1 =
      1126 by decide]
  rw [ite_eq_right hnormal]
  rw [show FloatFormat.binary64.fracWidth = 52 by decide, ite_eq_left hfracLe]
  rw [← hrounded]
  rw [show 3 * FloatFormat.binary64.bias + 2 * 52 - 2 = 3171 by decide]
  rw [ite_eq_right hoverflowGeneric]
  rw [show FloatFormat.binary64.bias + 2 * 52 - 2 = 1125 by decide]
  rw [hpow52]
  rw [hnormalized]
  by_cases hcarryTrue : carry = true
  · rw [ite_eq_left (hcarry.mp hcarryTrue)]
    have hroundedCarry : rounded.toNat = 0x0020000000000000 := by
      simpa [hpow53] using hcarry.mp hcarryTrue
    simp [hcarryTrue, hroundedCarry, hpow53']
  · have hcarryFalse : carry = false := Bool.eq_false_of_not_eq_true hcarryTrue
    rw [ite_eq_right (fun h => hcarryTrue (hcarry.mpr h))]
    have hroundedNot : rounded.toNat ≠ pow2 53 := by
      intro h
      apply hcarryTrue
      apply hcarry.mpr
      simpa using h
    simp [hcarryFalse, hroundedNot]

/--
Every result of `roundNormalProduct?` is the generic product rounding at scale
`(xExponent - 1) + (yExponent - 1)`. It shares the bound of `roundScaled_refines`, so fused
multiply-add reuses this pipeline after exact alignment.
-/
theorem roundNormalProduct_refines
    (sign : Bool) (xExponent yExponent : UInt64)
    (product : FloatLib.Numerics.FixedWord.UInt128) (leading : UInt64)
    (hxExponent : 0 < xExponent.toNat ∧ xExponent.toNat < 2047)
    (hyExponent : 0 < yExponent.toNat ∧ yExponent.toNat < 2047)
    (hleading : leading.toNat = product.toNat.log2)
    (hleadingRange : 53 ≤ leading.toNat ∧ leading.toNat ≤ 115)
    (result : Value)
    (hresult :
      roundNormalProduct? sign xExponent yExponent product leading =
        some result) :
    result =
      FiniteProductRound.round FloatFormat.binary64 sign product.toNat
        ((xExponent.toNat - 1) + (yExponent.toNat - 1)) := by
  have hscale := NativeSmallWord.productScale_toNat xExponent yExponent hxExponent.1 hyExponent.1
    (by omega)
  rw [← hscale]
  exact roundScaled_refines sign _ product leading (by rw [hscale]; omega) hleading
    hleadingRange result hresult

/-- Rounding two decoded normal binary64 significands in limbs agrees on success with exact
nearest-even product rounding. -/
theorem roundNormalLimb_refines (sign : Bool) (xExponent yExponent xMantissa yMantissa : UInt64)
    (hxExponent : 0 < xExponent.toNat ∧ xExponent.toNat < 2047)
    (hyExponent : 0 < yExponent.toNat ∧ yExponent.toNat < 2047)
    (hxMantissa : 2 ^ 52 ≤ xMantissa.toNat ∧ xMantissa.toNat < 2 ^ 53)
    (hyMantissa : 2 ^ 52 ≤ yMantissa.toNat ∧ yMantissa.toNat < 2 ^ 53)
    (result : Value) (hresult : roundNormalLimb? sign xExponent yExponent xMantissa yMantissa =
      some result) :
    result = FiniteProductRound.round FloatFormat.binary64 sign (xMantissa.toNat * yMantissa.toNat)
      ((xExponent.toNat - 1) + (yExponent.toNat - 1)) := by
  let product := FloatLib.Numerics.FixedWord.mul64 xMantissa yMantissa
  let leading := NativeTwoWordMul.productLeading FloatFormat.binary64 product
  have hproduct : product.toNat = xMantissa.toNat * yMantissa.toNat := by simp [product]
  have hleading : leading.toNat = product.toNat.log2 := by
    rw [hproduct]
    exact NativeTwoWordMul.productLeading_toNat _ (by decide) (by decide) _ _ hxMantissa hyMantissa
  have hrange : 53 ≤ leading.toNat ∧ leading.toNat ≤ 115 := by
    change (fun word : UInt64 => 53 ≤ word.toNat ∧ word.toNat ≤ 115)
      (if product.hi < ((1 : UInt64) <<< 41) then 104 else 105)
    split <;> decide
  rw [← hproduct]
  exact roundNormalProduct_refines sign _ _ product leading hxExponent hyExponent hleading hrange
    result hresult

/-- The compiled finite multiplication adapter equals the generic kernel `FiniteKernel.mul?`. -/
theorem mulFinite_eq (x y : Value) :
    mulFinite? x y = FiniteKernel.mul? x y :=
  FiniteKernel.mulRuntime_eq x y

/--
Every result of the binary64 normal-product kernel `mulNormalLimb?` is also the result of
`mulFinite?`.
-/
theorem mulNormalLimb_refines
    (x y result : Value)
    (hresult : mulNormalLimb? x y = some result) :
    mulFinite? x y = some result := by
  rw [mulFinite_eq]
  exact NativeTwoWordMul.mulNormal_refines NativeTwoWordMul.binary64_eligible x y result hresult

/-- Native binary64 decoding equals the width-generic compact decoder. -/
theorem decode_eq (x : Value) :
    decode? x = FiniteKernel.decode? x := by
  unfold decode? FiniteKernel.decode?
  dsimp only
  simp only [FiniteKernel.decodeMantissa, binary64_fracWidth]
  have hnonfinite :
      (!Model.isFinite x) = (Model.expField x == 2047) := by
    change (!Model.IEEE.isFinite x) = _
    unfold Model.IEEE.isFinite
    rw [binary64_expAllOnesNat]
    simp only [bne, Bool.not_not]
  rw [hnonfinite]
  let bits := toUInt64 x
  let exponent := expField bits
  let fraction := fracField bits
  have hexponent :
      exponent.toNat = Model.expField x := by
    simpa [exponent, bits] using expField_toNat x
  have hfraction :
      fraction.toNat = Model.fracField x := by
    simpa [fraction, bits] using fracField_toNat x
  have hsign :
      signBit bits = Model.signBit x := by
    simpa [bits] using signBit_eq x
  have hfractionLt : fraction.toNat < 2 ^ 52 := by
    simpa [fraction, bits] using fracField_lt x
  change
    (if exponent == (0x7ff : UInt64) then
        (none : Option FiniteKernel.Components)
      else
        some ({
          sign := signBit bits
          exponent := exponent.toNat
          mantissa := (finiteMantissa exponent fraction).toNat } :
            FiniteKernel.Components)) =
      if Model.expField x == 2047 then
        (none : Option FiniteKernel.Components)
      else
        some ({
          sign := Model.signBit x
          exponent := Model.expField x
          mantissa :=
            if Model.expField x == 0 then
              Model.fracField x
            else
              Model.pow2 52 +
                Model.fracField x } :
            FiniteKernel.Components)
  have hfield (value : UInt64) : exponent = value ↔ Model.expField x = value.toNat :=
    expField_eq_iff x value
  by_cases hexceptional : exponent = 0x7ff
  · have hgenericExceptional : Model.expField x = 2047 := (hfield _).mp hexceptional
    simp [hexceptional, hgenericExceptional]
  · have hgenericFinite : Model.expField x ≠ 2047 := fun h => hexceptional ((hfield _).mpr h)
    by_cases hexponentZero : exponent = 0
    · have hgenericZero : Model.expField x = 0 := (hfield _).mp hexponentZero
      simp [hexponentZero, hgenericZero, hfraction, hsign, finiteMantissa]
    · rw [finiteMantissa_toNat exponent fraction hfractionLt]
      have hgenericNonzero : Model.expField x ≠ 0 := fun h => hexponentZero ((hfield _).mpr h)
      simp [hexceptional, hgenericFinite, hexponentZero, hgenericNonzero,
        hexponent, hfraction, hsign]

/--
Native-storage finite addition equals the width-generic compact kernel.

The runtime calls the compiled `Internal.addComponents`, and `Internal.addComponents_eq`
identifies it with the exact `addComponents` behind `FiniteKernel.add?`.
-/
theorem addFiniteComponents_eq (x y : Value) :
    addFiniteComponents? x y = FiniteKernel.add? x y := by
  unfold addFiniteComponents? FiniteKernel.add?
  rw [decode_eq x, decode_eq y]
  cases FiniteKernel.decode? x <;> cases FiniteKernel.decode? y <;>
    simp [FiniteKernel.Internal.addComponents_eq]

/-- Native-storage finite addition is commutative. -/
theorem addFiniteComponents_comm (x y : Value) :
    addFiniteComponents? x y = addFiniteComponents? y x := by
  unfold addFiniteComponents?
  cases hx : decode? x with
  | none =>
      cases decode? y <;> simp
  | some dx =>
      cases hy : decode? y with
      | none => simp
      | some dy =>
          simp only [Option.some.injEq, FiniteKernel.Internal.addComponents_eq]
          exact FiniteKernel.addComponents_comm FloatFormat.binary64 dx dy

/-- Native-storage finite division equals the width-generic compact kernel. -/
theorem divFiniteComponents_eq (x y : Value) :
    divFiniteComponents? x y = FiniteKernel.div? x y := by
  unfold divFiniteComponents? FiniteKernel.div?
  rw [decode_eq x, decode_eq y]
  rfl

/--
Native-storage finite FMA equals the width-generic compact kernel.

As for addition, `Internal.fmaComponents_eq` identifies the compiled kernel with the exact
`fmaComponents` behind `FiniteKernel.fma?`.
-/
theorem fmaFiniteComponents_eq (x y z : Value) :
    fmaFiniteComponents? x y z = FiniteKernel.fma? x y z := by
  unfold fmaFiniteComponents? FiniteKernel.fma?
  rw [decode_eq x, decode_eq y, decode_eq z]
  cases FiniteKernel.decode? x <;> cases FiniteKernel.decode? y <;>
    cases FiniteKernel.decode? z <;> simp [FiniteKernel.Internal.fmaComponents_eq]

end FloatLib.Floats.Formats.BinaryInterchange.Model.NativeBinary64
