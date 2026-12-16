/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.ExecFloat.Backends.Compiled.FixedLimb.Pair.Core.Proof
public import FloatLib.Floats.ExecFloat.Backends.Compiled.FixedLimb.Pair.Multiplication.Runtime
public import FloatLib.Kernels.FixedWord.LimbRound.Proof

import FloatLib.Floats.ExecFloat.Backends.Compiled.Word.Small.Core.Proof
import FloatLib.Floats.Formats.BinaryInterchange.ModelRounding.Proof

/-!
# Correctness of two-word normal multiplication

At runtime the kernel multiplies two normal significands exactly in four native words, rounds the
product of at most `2 * fracWidth + 2` bits to nearest even, and packs a normal result. Subnormal
operands and results, overflow, NaNs, and infinities are left to the operation dispatcher.
`roundNormalProduct_refines` accepts any four-limb magnitude in
`[2^(2 * fracWidth), 2^(2 * fracWidth + 3))` together with its leading-bit position.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model.NativePair

open FloatLib.Numerics.FixedWord

variable {fmt : FloatFormat}

/-! ## Scalar carry arithmetic -/

/-- `multiplyLimbs`, with its scalar carries, is `mul128`. -/
@[simp] theorem multiplyLimbs_eq_mul128 (x y : UInt128) :
    multiplyLimbs x y = mul128 x y := rfl

/-- `roundProduct`, with its scalar carries, is `roundShiftRightEven128` for every shift. -/
@[simp] theorem roundProduct_eq_roundShiftRightEven128 (value : UInt256) (shift : Nat) :
    roundProduct value shift = value.roundShiftRightEven128 shift := by
  dsimp only [roundProduct, UInt256.roundShiftRightEven128]
  split_ifs <;> simp_all [UInt128.increment, add64]

/-! ## Threshold words -/

/-- A threshold built from the bias and fraction width fits a native word. -/
private theorem threshold_toNat (h : Eligible fmt) (value : Nat)
    (hvalue : value ≤ 3 * fmt.bias + 2 * fmt.fracWidth) :
    (UInt64.ofNat value).toNat = value := by
  rw [UInt64.toNat_ofNat']
  apply Nat.mod_eq_of_lt
  have hbias := h.bias_lt
  have hfrac := h.frac_le
  norm_num at hbias ⊢
  omega

/-- The first normal leading-bit position fits a native word. -/
theorem normalThreshold_toNat (h : Eligible fmt) :
    (UInt64.ofNat (fmt.bias + 2 * fmt.fracWidth - 1)).toNat =
      fmt.bias + 2 * fmt.fracWidth - 1 :=
  threshold_toNat h _ (by omega)

/-- The largest finite normal leading-bit position fits a native word. -/
theorem overflowThreshold_toNat (h : Eligible fmt) :
    (UInt64.ofNat (3 * fmt.bias + 2 * fmt.fracWidth - 2)).toNat =
      3 * fmt.bias + 2 * fmt.fracWidth - 2 :=
  threshold_toNat h _ (by omega)

/-- The product exponent offset fits a native word. -/
theorem exponentOffset_toNat (h : Eligible fmt) :
    (UInt64.ofNat (fmt.bias + 2 * fmt.fracWidth - 2)).toNat =
      fmt.bias + 2 * fmt.fracWidth - 2 :=
  threshold_toNat h _ (by omega)

/-- The fraction width fits a native word. -/
theorem fracWidth_toNat (h : Eligible fmt) :
    (UInt64.ofNat fmt.fracWidth).toNat = fmt.fracWidth :=
  threshold_toNat h _ (by omega)

/-! ## Rounding a four-limb magnitude -/

/--
If `leading` is the leading-bit position of `product` and lies in
`[2 * fracWidth, 2 * fracWidth + 2]`, rounding `product` with `roundShiftRightEven128` by
`leading - fracWidth` bits is nearest-even rounding of its value by `log2 - fracWidth` bits.
-/
private theorem roundShiftRightEven128_leading_toNat (h : Eligible fmt)
    (product : UInt256) (leading : UInt64)
    (hleading : leading.toNat = product.toNat.log2)
    (hleadingRange :
      2 * fmt.fracWidth ≤ leading.toNat ∧ leading.toNat ≤ 2 * fmt.fracWidth + 2) :
    (product.roundShiftRightEven128 (leading - UInt64.ofNat fmt.fracWidth).toNat).toNat =
      Numerics.roundShiftRightEven product.toNat (product.toNat.log2 - fmt.fracWidth) := by
  have hfrac := h.frac_gt
  have hfracLe := h.frac_le
  have hfracWord := fracWidth_toNat h
  have hleadingWord : UInt64.ofNat fmt.fracWidth ≤ leading := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [hfracWord]
    omega
  have hshift :
      (leading - UInt64.ofNat fmt.fracWidth).toNat =
        product.toNat.log2 - fmt.fracWidth := by
    rw [UInt64.toNat_sub_of_le _ _ hleadingWord, hleading, hfracWord]
  have hquotient :
      (product.toNat >>> (leading - UInt64.ofNat fmt.fracWidth).toNat) + 1 < 2 ^ 128 := by
    rw [Nat.shiftRight_eq_div_pow, hshift]
    have hdiv :
        product.toNat / 2 ^ (product.toNat.log2 - fmt.fracWidth) <
          2 ^ (fmt.fracWidth + 1) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
        show fmt.fracWidth + 1 + (product.toNat.log2 - fmt.fracWidth) =
          product.toNat.log2 + 1 by omega]
      exact Nat.lt_log2_self
    have hcapacity : 2 ^ (fmt.fracWidth + 1) < 2 ^ 128 :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  rw [UInt256.roundShiftRightEven128_toNat product _
    (by rw [hshift]; omega) (by rw [hshift]; omega) hquotient, hshift]

/--
Carry normalization by `isCarry` takes a rounded significand in
`[2^fracWidth, 2^(fracWidth + 1)]` to a significand in `[2^fracWidth, 2^(fracWidth + 1))`.
-/
private theorem normalizeCarry_bounds (h : Eligible fmt) (rounded : UInt128)
    (hlower : 2 ^ fmt.fracWidth ≤ rounded.toNat)
    (hupper : rounded.toNat ≤ 2 ^ (fmt.fracWidth + 1)) :
    2 ^ fmt.fracWidth ≤ (normalizeCarry fmt (isCarry fmt rounded) rounded).toNat ∧
      (normalizeCarry fmt (isCarry fmt rounded) rounded).toNat < 2 ^ (fmt.fracWidth + 1) := by
  rw [normalizeCarry_toNat h]
  by_cases hcarry : isCarry fmt rounded = true
  · rw [ite_eq_left hcarry, pow2_eq_two_pow]
    exact ⟨le_rfl, Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)⟩
  · rw [ite_eq_right hcarry]
    refine ⟨hlower, lt_of_le_of_ne hupper fun heq => hcarry ((isCarry_iff h rounded).mpr ?_)⟩
    rwa [pow2_eq_two_pow]

/--
Packing a significand in `[2^fracWidth, 2^(fracWidth + 1))` with exponent word
`position - (bias + 2 * fracWidth - 2)` is `ofFields` with exponent
`position.toNat - (bias + 2 * fracWidth - 2)`, for every position from `bias + 2 * fracWidth - 2`
to `3 * bias + 2 * fracWidth - 2`.
-/
private theorem packNormal_position_eq_ofFields (h : Eligible fmt) (sign : Bool)
    (position : UInt64) (mantissa : UInt128)
    (hpositionLower : fmt.bias + 2 * fmt.fracWidth - 2 ≤ position.toNat)
    (hpositionUpper : position.toNat ≤ 3 * fmt.bias + 2 * fmt.fracWidth - 2)
    (hmantissaLower : 2 ^ fmt.fracWidth ≤ mantissa.toNat)
    (hmantissaUpper : mantissa.toNat < 2 ^ (fmt.fracWidth + 1)) :
    packNormal fmt sign (position - UInt64.ofNat (fmt.bias + 2 * fmt.fracWidth - 2)) mantissa =
      ofFields fmt sign (position.toNat - (fmt.bias + 2 * fmt.fracWidth - 2))
        (mantissa.toNat - pow2 fmt.fracWidth) := by
  have hoffsetWord := exponentOffset_toNat h
  have hexponentLe : UInt64.ofNat (fmt.bias + 2 * fmt.fracWidth - 2) ≤ position := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [hoffsetWord]
    exact hpositionLower
  have hexponentNat :
      (position - UInt64.ofNat (fmt.bias + 2 * fmt.fracWidth - 2)).toNat =
        position.toNat - (fmt.bias + 2 * fmt.fracWidth - 2) := by
    rw [UInt64.toNat_sub_of_le _ _ hexponentLe, hoffsetWord]
  have hexponentBound :
      (position - UInt64.ofNat (fmt.bias + 2 * fmt.fracWidth - 2)).toNat <
        2 ^ fmt.expWidth := by
    rw [hexponentNat, fmt.two_pow_expWidth_eq_two_mul_bias_add_two]
    omega
  rw [packNormal_eq_ofFields h sign _ mantissa hexponentBound hmantissaLower hmantissaUpper,
    hexponentNat]

/-- The fixed-limb normal branch agrees with generic unsigned product rounding. -/
theorem roundNormalProduct_refines (h : Eligible fmt)
    (sign : Bool) (xExponent yExponent : UInt64)
    (product : UInt256) (leading : UInt64)
    (hxExponent : 0 < xExponent.toNat ∧ xExponent.toNat < fmt.expAllOnesNat)
    (hyExponent : 0 < yExponent.toNat ∧ yExponent.toNat < fmt.expAllOnesNat)
    (hleading : leading.toNat = product.toNat.log2)
    (hleadingRange :
      2 * fmt.fracWidth ≤ leading.toNat ∧ leading.toNat ≤ 2 * fmt.fracWidth + 2)
    (result : Model fmt)
    (hresult :
      roundNormalProduct? sign xExponent yExponent product leading = some result) :
    result =
      FiniteProductRound.round fmt sign product.toNat
        ((xExponent.toNat - 1) + (yExponent.toNat - 1)) := by
  have hfrac := h.frac_gt
  have hfracLe := h.frac_le
  have hallOnes := fmt.expAllOnesNat_eq_two_mul_bias_add_one
  have hbias := h.bias_lt
  have hnormalWord := normalThreshold_toNat h
  have hoverflowWord := overflowThreshold_toNat h
  have hlog2Ge : 2 * fmt.fracWidth ≤ product.toNat.log2 := hleading ▸ hleadingRange.1
  obtain ⟨words, hresult, hwords⟩ := Option.map_eq_some_iff.mp hresult
  unfold roundNormalProductWords? at hresult
  let scale := (xExponent - 1) + (yExponent - 1)
  let position := leading + scale
  have hscale : scale.toNat = (xExponent.toNat - 1) + (yExponent.toNat - 1) :=
    NativeSmallWord.productScale_toNat xExponent yExponent hxExponent.1 hyExponent.1 (by
      norm_num at hbias ⊢
      omega)
  have hposition :
      position.toNat =
        product.toNat.log2 + ((xExponent.toNat - 1) + (yExponent.toNat - 1)) := by
    unfold position
    rw [UInt64.toNat_add, hleading, hscale]
    apply Nat.mod_eq_of_lt
    norm_num at hbias ⊢
    omega
  by_cases hsubnormal : position < UInt64.ofNat (fmt.bias + 2 * fmt.fracWidth - 1)
  · simp [position, scale, hsubnormal] at hresult
  change ¬leading + (xExponent - 1 + (yExponent - 1)) <
    UInt64.ofNat (fmt.bias + 2 * fmt.fracWidth - 1) at hsubnormal
  let rounded := product.roundShiftRightEven128 (leading - UInt64.ofNat fmt.fracWidth).toNat
  let carry := isCarry fmt rounded
  let normalizedPosition := if carry then position + 1 else position
  by_cases hoverflow :
      UInt64.ofNat (3 * fmt.bias + 2 * fmt.fracWidth - 2) < normalizedPosition
  · have hprocessed := hresult
    simp only [hsubnormal, ↓reduceIte, roundProduct_eq_roundShiftRightEven128,
      Option.ite_none_left_eq_some, UInt64.not_lt, Option.some.injEq] at hprocessed
    have hle : normalizedPosition ≤ UInt64.ofNat (3 * fmt.bias + 2 * fmt.fracWidth - 2) := by
      simpa [normalizedPosition, carry, rounded, position, scale] using hprocessed.1
    have hleNat := UInt64.le_iff_toNat_le.mp hle
    have hltNat := UInt64.lt_iff_toNat_lt.mp hoverflow
    omega
  have hprocessed := hresult
  simp only [hsubnormal, ↓reduceIte, roundProduct_eq_roundShiftRightEven128,
    Option.ite_none_left_eq_some, UInt64.not_lt, Option.some.injEq] at hprocessed
  have hpackResult :
      packNormal fmt sign
          (normalizedPosition - UInt64.ofNat (fmt.bias + 2 * fmt.fracWidth - 2))
          (normalizeCarry fmt carry rounded) =
        result := by
    rw [packNormal, ← hwords]
    congr 1
    simpa [position, scale, rounded, carry, normalizedPosition] using hprocessed.2
  have hproductNe : product.toNat ≠ 0 := by
    intro hzero
    rw [hzero, Nat.log2_zero] at hlog2Ge
    omega
  have hnormal :
      ¬product.toNat.log2 + ((xExponent.toNat - 1) + (yExponent.toNat - 1)) <
        fmt.bias + 2 * fmt.fracWidth - 1 := by
    intro hlt
    apply hsubnormal
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [hposition, hnormalWord]
    exact hlt
  have hfracLog : fmt.fracWidth ≤ product.toNat.log2 := by omega
  have hrounded :
      rounded.toNat =
        Numerics.roundShiftRightEven product.toNat (product.toNat.log2 - fmt.fracWidth) :=
    roundShiftRightEven128_leading_toNat h product leading hleading hleadingRange
  have hcarry : carry = true ↔ rounded.toNat = pow2 (fmt.fracWidth + 1) :=
    isCarry_iff h rounded
  have hroundedLower : 2 ^ fmt.fracWidth ≤ rounded.toNat := by
    rw [hrounded]
    simpa [roundMantissaToLeadingBitEven, hfracLog, pow2_eq_two_pow] using
      pow2_le_roundMantissaToLeadingBitEven product.toNat fmt.fracWidth hproductNe
  have hroundedUpper : rounded.toNat ≤ 2 ^ (fmt.fracWidth + 1) := by
    rw [hrounded]
    simpa [roundMantissaToLeadingBitEven, hfracLog, pow2_eq_two_pow] using
      roundMantissaToLeadingBitEven_le_pow2_succ product.toNat fmt.fracWidth
  obtain ⟨hnormalizedLower, hnormalizedUpper⟩ :=
    normalizeCarry_bounds h rounded hroundedLower hroundedUpper
  have hpositionAdd : (position + 1).toNat = position.toNat + 1 := by
    rw [UInt64.toNat_add]
    change (position.toNat + 1) % 2 ^ 64 = position.toNat + 1
    apply Nat.mod_eq_of_lt
    rw [hposition]
    norm_num at hbias ⊢
    omega
  have hnormalized :
      normalizedPosition.toNat =
        if rounded.toNat = pow2 (fmt.fracWidth + 1) then
          product.toNat.log2 + ((xExponent.toNat - 1) + (yExponent.toNat - 1)) + 1
        else
          product.toNat.log2 + ((xExponent.toNat - 1) + (yExponent.toNat - 1)) := by
    by_cases hcarryTrue : carry = true
    · rw [ite_eq_left (hcarry.mp hcarryTrue)]
      simp [normalizedPosition, hcarryTrue, hpositionAdd, hposition]
    · have hcarryFalse : carry = false := Bool.eq_false_of_not_eq_true hcarryTrue
      rw [ite_eq_right (fun hc => hcarryTrue (hcarry.mpr hc))]
      simp [normalizedPosition, hcarryFalse, hposition]
  have hoverflowGeneric :
      ¬3 * fmt.bias + 2 * fmt.fracWidth - 2 <
        if rounded.toNat = pow2 (fmt.fracWidth + 1) then
          product.toNat.log2 + ((xExponent.toNat - 1) + (yExponent.toNat - 1)) + 1
        else
          product.toNat.log2 + ((xExponent.toNat - 1) + (yExponent.toNat - 1)) := by
    rw [← hnormalized]
    intro hlt
    apply hoverflow
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [hoverflowWord]
    exact hlt
  have hnormalizedPositionLower :
      fmt.bias + 2 * fmt.fracWidth - 2 ≤ normalizedPosition.toNat := by
    rw [hnormalized]
    split <;> omega
  have hnormalizedPositionUpper :
      normalizedPosition.toNat ≤ 3 * fmt.bias + 2 * fmt.fracWidth - 2 := by
    rw [hnormalized]
    exact Nat.not_lt.mp hoverflowGeneric
  have hresultEq :
      ofFields fmt sign
          (normalizedPosition.toNat - (fmt.bias + 2 * fmt.fracWidth - 2))
          ((normalizeCarry fmt carry rounded).toNat - pow2 fmt.fracWidth) =
        result :=
    (packNormal_position_eq_ofFields h sign normalizedPosition _ hnormalizedPositionLower
      hnormalizedPositionUpper hnormalizedLower hnormalizedUpper).symm.trans hpackResult
  rw [← hresultEq]
  unfold FiniteProductRound.round
  simp only [beq_iff_eq, hproductNe, ite_false]
  rw [ite_eq_right hnormal, ite_eq_left hfracLog, ← hrounded,
    ite_eq_right hoverflowGeneric, hnormalized,
    normalizeCarry_toNat h]
  by_cases hcarryTrue : carry = true
  · have hroundedCarry := hcarry.mp hcarryTrue
    rw [ite_eq_left hroundedCarry, ite_eq_left hcarryTrue, ite_eq_left hroundedCarry]
  · have hroundedNot : ¬rounded.toNat = pow2 (fmt.fracWidth + 1) :=
      fun hc => hcarryTrue (hcarry.mpr hc)
    rw [ite_eq_right hroundedNot, ite_eq_right hcarryTrue, ite_eq_right hroundedNot]

/-! ## Normal products -/

private theorem roundNormalLimb_refines (h : Eligible fmt)
    (sign : Bool) (xExponent yExponent : UInt64)
    (xMantissa yMantissa : UInt128)
    (hxExponent : 0 < xExponent.toNat ∧ xExponent.toNat < fmt.expAllOnesNat)
    (hyExponent : 0 < yExponent.toNat ∧ yExponent.toNat < fmt.expAllOnesNat)
    (hxMantissa :
      2 ^ fmt.fracWidth ≤ xMantissa.toNat ∧ xMantissa.toNat < 2 ^ (fmt.fracWidth + 1))
    (hyMantissa :
      2 ^ fmt.fracWidth ≤ yMantissa.toNat ∧ yMantissa.toNat < 2 ^ (fmt.fracWidth + 1))
    (result : Model fmt)
    (hresult :
      roundNormalLimb? sign xExponent yExponent xMantissa yMantissa = some result) :
    result =
      FiniteProductRound.round fmt sign
        (xMantissa.toNat * yMantissa.toNat)
        ((xExponent.toNat - 1) + (yExponent.toNat - 1)) := by
  let product := mul128 xMantissa yMantissa
  have hproduct : product.toNat = xMantissa.toNat * yMantissa.toNat := by
    simp [product]
  have hproductLower : 2 ^ (2 * fmt.fracWidth) ≤ product.toNat := by
    rw [hproduct, two_mul, pow_add]
    exact Nat.mul_le_mul hxMantissa.1 hyMantissa.1
  have hproductUpper : product.toNat < 2 ^ (2 * fmt.fracWidth + 2) := by
    rw [hproduct, show 2 * fmt.fracWidth + 2 = (fmt.fracWidth + 1) + (fmt.fracWidth + 1) by omega,
      pow_add]
    exact Nat.mul_lt_mul'' hxMantissa.2 hyMantissa.2
  have hproductNe : product.toNat ≠ 0 :=
    Nat.ne_of_gt (lt_of_lt_of_le (Nat.two_pow_pos _) hproductLower)
  have hlogLower : 2 * fmt.fracWidth ≤ product.toNat.log2 :=
    (Nat.le_log2 hproductNe).2 hproductLower
  have hlogUpper : product.toNat.log2 < 2 * fmt.fracWidth + 2 :=
    (Nat.log2_lt hproductNe).2 hproductUpper
  have hleading : (UInt64.ofNat product.log2).toNat = product.toNat.log2 := by
    rw [UInt256.log2_toNat, UInt64.toNat_ofNat']
    apply Nat.mod_eq_of_lt
    have hfrac := h.frac_le
    omega
  rw [← hproduct]
  apply roundNormalProduct_refines h sign xExponent yExponent product
    (UInt64.ofNat product.log2) hxExponent hyExponent hleading
    (by rw [hleading]; omega) result
  simpa [roundNormalLimb?, product] using hresult

/-- Every result the pair multiplication kernel accepts is also returned by `FiniteKernel.mul?`. -/
theorem mulNormalLimb_refines (h : Eligible fmt)
    (x y result : Model fmt)
    (hresult : mulNormalLimb? x y = some result) :
    FiniteKernel.mul? x y = some result := by
  let xWords := toWords x
  let yWords := toWords y
  let xExponent := expField fmt xWords.hi
  let yExponent := expField fmt yWords.hi
  let xHigh := fracHigh fmt xWords.hi
  let yHigh := fracHigh fmt yWords.hi
  let xMantissa := normalMantissa fmt xHigh xWords.lo
  let yMantissa := normalMantissa fmt yHigh yWords.lo
  by_cases hxZero : xExponent = 0
  · simp [mulNormalLimb?, mulNormalWords?, xWords, xExponent, hxZero] at hresult
  by_cases hxExceptional : xExponent = expAllOnes fmt
  · simp [mulNormalLimb?, mulNormalWords?, xWords, xExponent, hxExceptional] at hresult
  by_cases hyZero : yExponent = 0
  · simp [mulNormalLimb?, mulNormalWords?, yWords, yExponent, hyZero] at hresult
  by_cases hyExceptional : yExponent = expAllOnes fmt
  · simp [mulNormalLimb?, mulNormalWords?, yWords, yExponent, hyExceptional] at hresult
  have hround :
      roundNormalLimb?
          (Bool.xor (signBit fmt xWords.hi) (signBit fmt yWords.hi))
          xExponent yExponent xMantissa yMantissa =
        some result := by
    simpa [mulNormalLimb?, mulNormalWords?, roundNormalLimb?, roundNormalProduct?, xWords, yWords,
      xExponent, yExponent, xHigh, yHigh, xMantissa, yMantissa, hxZero, hxExceptional,
      hyZero, hyExceptional] using hresult
  have hxExponentBounds :=
    normalExponent_bounds h x hxZero hxExceptional
  have hyExponentBounds :=
    normalExponent_bounds h y hyZero hyExceptional
  have hxMantissaBounds :=
    normalMantissa_bounds h xHigh xWords.lo (fracHigh_lt h xWords.hi)
  have hyMantissaBounds :=
    normalMantissa_bounds h yHigh yWords.lo (fracHigh_lt h yWords.hi)
  have hrefines :=
    roundNormalLimb_refines h
      (Bool.xor (signBit fmt xWords.hi) (signBit fmt yWords.hi))
      xExponent yExponent xMantissa yMantissa
      hxExponentBounds hyExponentBounds hxMantissaBounds hyMantissaBounds
      result hround
  have hxMantissaNe :
      (normalMantissa fmt (fracHigh fmt (toWords x).hi) (toWords x).lo).toNat ≠ 0 :=
    Nat.ne_of_gt (lt_of_lt_of_le (Nat.two_pow_pos _) hxMantissaBounds.1)
  have hyMantissaNe :
      (normalMantissa fmt (fracHigh fmt (toWords y).hi) (toWords y).lo).toNat ≠ 0 :=
    Nat.ne_of_gt (lt_of_lt_of_le (Nat.two_pow_pos _) hyMantissaBounds.1)
  unfold FiniteKernel.mul?
  rw [decode_of_normalExponent h x hxZero hxExceptional,
    decode_of_normalExponent h y hyZero hyExceptional]
  simp only [Bool.or_eq_true, beq_iff_eq, hxMantissaNe, hyMantissaNe, or_self, ↓reduceIte,
    h.isIEEE, FiniteKernel.scale, Nat.ne_of_gt hxExponentBounds.1,
    Nat.ne_of_gt hyExponentBounds.1, Option.some.injEq]
  exact hrefines.symm

end FloatLib.Floats.Formats.BinaryInterchange.Model.NativePair
