/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.ExecFloat.Backends.Compiled.Generic.Kernel.Runtime
public import FloatLib.Floats.ExecFloat.Backends.Compiled.Word.Quotient.Proof
public import FloatLib.Floats.ExecFloat.Backends.Compiled.Word.Small.Div.Runtime

import FloatLib.Floats.ExecFloat.Backends.Compiled.Word.NormalPair.Proof

/-!
# Correctness of native one-word finite division

The one-word quotient kernel only computes cases whose normalized quotient and rounding evidence fit
its fixed-width budget. Every IEEE descriptor stored in one word meets that budget, because the sign
and at least two exponent bits leave at most 61 fraction bits. The refinement relates the kernel's
logarithms, restoring quotient, guard and sticky information, and packed result to the complete
format-generic quotient rounder.

Under `NativeSmallWord.StorageEligible`, `divNormal_refines_of_storage` identifies every accepted
result with `FiniteKernel.div?`. Declined inputs use the dispatcher's exact generic fallback.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model.NativeSmallWordDiv

open FloatLib.Numerics.FixedWord.RestoringQuotient

private theorem encodedExponent_fit
    (fmt : FloatFormat) (hwidth : fmt.bitWidth ≤ 64)
    (exponent : Int)
    (hmin : fmt.ieeeMinNormalExponent ≤ exponent)
    (hmax : exponent ≤ Int.ofNat fmt.ieeeMaxNormalExponent) :
    Int.toNat (exponent + Int.ofNat fmt.bias) < 2 ^ 64 := by
  unfold FloatFormat.ieeeMinNormalExponent at hmin
  unfold FloatFormat.ieeeMaxNormalExponent at hmax
  have hexpWidth : fmt.expWidth ≤ 62 := by
    have hfracPos := fmt.fracWidth_pos
    unfold FloatFormat.bitWidth at hwidth
    omega
  have hpow :
      2 ^ fmt.expWidth ≤ 2 ^ 62 :=
    Nat.pow_le_pow_right (by decide) hexpWidth
  have hbias : fmt.bias < 2 ^ 62 :=
    (FloatFormat.bias_lt_pow_expWidth fmt).trans_le hpow
  have hnonnegative : 0 ≤ exponent + Int.ofNat fmt.bias := by
    omega
  have hbiasInt :
      Int.ofNat fmt.bias < Int.ofNat (2 ^ 62) :=
    Int.ofNat_lt.mpr hbias
  have hupper :
      exponent + Int.ofNat fmt.bias < Int.ofNat (2 ^ 63) := by
    calc
      exponent + Int.ofNat fmt.bias
          ≤ Int.ofNat fmt.bias + Int.ofNat fmt.bias :=
        by
          simpa [add_comm] using
            add_le_add_right hmax (Int.ofNat fmt.bias)
      _ < Int.ofNat (2 ^ 62) + Int.ofNat (2 ^ 62) :=
        add_lt_add hbiasInt hbiasInt
      _ = Int.ofNat (2 ^ 63) := by norm_num
  have htoNat :
      Int.toNat (exponent + Int.ofNat fmt.bias) < 2 ^ 63 := by
    rw [← Int.ofNat_lt]
    rw [Int.toNat_of_nonneg hnonnegative]
    exact hupper
  exact htoNat.trans (by norm_num)

/--
The one-word quotient rounder with the format's named normal exponent bounds in place of the
machine-word bias.

`roundNormalNative?` reads its bounds from `NativeSmallWord.biasInt` so that compiled code does no
`Nat` shift per call. This proof-facing twin is the same computation stated with
`ieeeMinNormalExponent`, `ieeeMaxNormalExponent`, and `bias`, and `roundNormalNative_eq_bounds`
identifies the two for every one-word format.
-/
def roundNormalNativeBounds? (fmt : FloatFormat) (sign : Bool)
    (num den : UInt64) (exponent : Int) : Option (Model fmt) :=
  let rationalExponent :=
    floorLog2RatWord num den
  let totalExponent := rationalExponent + exponent
  if totalExponent < fmt.ieeeMinNormalExponent ||
      Int.ofNat fmt.ieeeMaxNormalExponent < totalExponent then
    none
  else
    let shift :=
      Int.toNat (Int.ofNat fmt.fracWidth - rationalExponent)
    let roundedMantissa :=
      roundScaledQuotient num den shift
    let carry :=
      roundedMantissa == NativeSmallWord.carryBit fmt
    let normalizedExponent :=
      if carry then totalExponent + 1 else totalExponent
    if Int.ofNat fmt.ieeeMaxNormalExponent < normalizedExponent then
      none
    else
      let normalizedMantissa :=
        if carry then NativeSmallWord.hiddenBit fmt else roundedMantissa
      let encodedExponent :=
        UInt64.ofNat
          (Int.toNat (normalizedExponent + Int.ofNat fmt.bias))
      let fraction :=
        normalizedMantissa - NativeSmallWord.hiddenBit fmt
      some <| NativeSmallWord.ofWord <|
        NativeSmallWord.packFields fmt sign encodedExponent fraction

/-- The machine-word bias rounder is the rounder with the format's named exponent bounds. -/
theorem roundNormalNative_eq_bounds
    (fmt : FloatFormat) (hwidth : fmt.bitWidth ≤ 64)
    (sign : Bool) (num den : UInt64) (exponent : Int) :
    roundNormalNative? fmt sign num den exponent =
      roundNormalNativeBounds? fmt sign num den exponent := by
  unfold roundNormalNative? roundNormalNativeBounds?
  rw [NativeSmallWord.biasInt_eq hwidth]
  rfl

/--
For a one-word format, packing the biased exponent `exponent + bias` of a normal-range exponent
with a significand word of value at least `2 ^ fracWidth`, minus the implicit bit, gives
`Model.ofFields` with that biased exponent and the fraction `mantissa.toNat - 2 ^ fracWidth`.
-/
private theorem ofWord_packFields_normal
    (fmt : FloatFormat) (hwidth : fmt.bitWidth ≤ 64) (sign : Bool)
    (exponent : Int)
    (hmin : fmt.ieeeMinNormalExponent ≤ exponent)
    (hmax : exponent ≤ Int.ofNat fmt.ieeeMaxNormalExponent)
    (mantissa : UInt64) (hmantissa : 2 ^ fmt.fracWidth ≤ mantissa.toNat) :
    NativeSmallWord.ofWord (fmt := fmt)
        (NativeSmallWord.packFields fmt sign
          (UInt64.ofNat (Int.toNat (exponent + Int.ofNat fmt.bias)))
          (mantissa - NativeSmallWord.hiddenBit fmt)) =
      Model.ofFields fmt sign (Int.toNat (exponent + Int.ofNat fmt.bias))
        (mantissa.toNat - 2 ^ fmt.fracWidth) := by
  have hhidden := NativeSmallWord.hiddenBit_toNat_of_width fmt hwidth
  rw [NativeSmallWord.ofWord_packFields hwidth,
    UInt64.toNat_ofNat_of_lt' (encodedExponent_fit fmt hwidth exponent hmin hmax),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hhidden]

/--
For a one-word format, the carry handling, overflow test and field packing that end
`roundNormalNativeBounds?` agree with the same steps of `normalSpec?` applied to the rounded word's
natural value, whenever that value is at least `2 ^ fracWidth` and the leading exponent is at least
`ieeeMinNormalExponent`.
-/
private theorem finish_eq_spec
    (fmt : FloatFormat) (hwidth : fmt.bitWidth ≤ 64) (sign : Bool)
    (rounded : UInt64) (roundedNat : Nat) (hrounded : rounded.toNat = roundedNat)
    (hlower : 2 ^ fmt.fracWidth ≤ roundedNat)
    (totalExponent : Int) (hmin : fmt.ieeeMinNormalExponent ≤ totalExponent) :
    (let carry := rounded == NativeSmallWord.carryBit fmt
      let normalizedExponent :=
        if carry then totalExponent + 1 else totalExponent
      if Int.ofNat fmt.ieeeMaxNormalExponent < normalizedExponent then
        none
      else
        let normalizedMantissa :=
          if carry then NativeSmallWord.hiddenBit fmt else rounded
        let encodedExponent :=
          UInt64.ofNat
            (Int.toNat (normalizedExponent + Int.ofNat fmt.bias))
        let fraction :=
          normalizedMantissa - NativeSmallWord.hiddenBit fmt
        some <| NativeSmallWord.ofWord <|
          NativeSmallWord.packFields fmt sign encodedExponent fraction) =
      (let carry := roundedNat == Model.pow2 (fmt.fracWidth + 1)
        let normalizedExponent :=
          if carry then totalExponent + 1 else totalExponent
        if Int.ofNat fmt.ieeeMaxNormalExponent < normalizedExponent then
          none
        else
          let normalizedMantissa :=
            if carry then Model.pow2 fmt.fracWidth else roundedNat
          some <| Model.ofFields fmt sign
            (Int.toNat (normalizedExponent + Int.ofNat fmt.bias))
            (normalizedMantissa - Model.pow2 fmt.fracWidth)) := by
  have hhidden := NativeSmallWord.hiddenBit_toNat_of_width fmt hwidth
  have hcarry :
      (rounded == NativeSmallWord.carryBit fmt) =
        (roundedNat == Model.pow2 (fmt.fracWidth + 1)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    rw [← UInt64.toNat_inj, hrounded,
      NativeSmallWord.carryBit_toNat_of_width fmt hwidth, Model.pow2_eq_two_pow]
  simp only [hcarry, Model.pow2_eq_two_pow]
  cases roundedNat == 2 ^ (fmt.fracWidth + 1)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · rw [ofWord_packFields_normal fmt hwidth sign totalExponent hmin (by omega) rounded
        (by omega), hrounded]
  · simp only [↓reduceIte]
    split
    · rfl
    · rw [ofWord_packFields_normal fmt hwidth sign (totalExponent + 1) (by omega) (by omega)
        (NativeSmallWord.hiddenBit fmt) (by omega), hhidden]

/--
For nonzero significands of at most `fracWidth + 1` bits, the native normal-range quotient rounder
of a one-word format returns the generic normal-range specification `normalSpec?`, declines
included. The binary64 division kernel is this rounder at binary64.
-/
theorem roundNormalNative_eq_spec
    (fmt : FloatFormat)
    (hwidth : fmt.bitWidth ≤ 64)
    (sign : Bool) (num den : UInt64) (exponent : Int)
    (hnum : num ≠ 0) (hden : den ≠ 0)
    (hnumFit : num.toNat < 2 ^ (fmt.fracWidth + 1))
    (hdenFit : den.toNat < 2 ^ (fmt.fracWidth + 1)) :
    roundNormalNative? fmt sign num den exponent =
      FiniteQuotientRound.normalSpec? fmt sign
        num.toNat den.toNat exponent := by
  have hfracWidth : fmt.fracWidth ≤ 61 := by
    have hexp := fmt.expWidth_ge_two
    have hbits : fmt.bitWidth = 1 + fmt.expWidth + fmt.fracWidth := rfl
    omega
  have hnumNat : num.toNat ≠ 0 := by
    simpa [← UInt64.toNat_inj] using hnum
  have hdenNat : den.toNat ≠ 0 := by
    simpa [← UInt64.toNat_inj] using hden
  have hnumZero : (num.toNat == 0) = false := by
    simp [hnumNat]
  have hdenZero : (den.toNat == 0) = false := by
    simp [hdenNat]
  have hfloor :=
    floorLog2RatWord_eq num den hden
  have hdenFit63 : den.toNat < 2 ^ 63 := by
    have hpow :
        2 ^ (fmt.fracWidth + 1) ≤ 2 ^ 63 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact hdenFit.trans_le (hpow.trans (by norm_num))
  have hquotient :=
    roundScaledQuotient_toNat num den
      (Int.toNat
        (Int.ofNat fmt.fracWidth -
          floorLog2RatWord num den))
      hden hdenFit63
      (NativeWordQuotient.quotient_lt_two_pow_63
        fmt num den hnumFit (by omega))
  rw [roundNormalNative_eq_bounds fmt hwidth]
  unfold roundNormalNativeBounds? FiniteQuotientRound.normalSpec?
  rw [← hfloor]
  by_cases hlow :
      floorLog2RatWord num den + exponent <
        fmt.ieeeMinNormalExponent
  · simp [hlow, hnumZero, hdenZero]
  by_cases hhigh :
      Int.ofNat fmt.ieeeMaxNormalExponent <
        floorLog2RatWord num den + exponent
  · simp only [hnumZero, hdenZero]
    simp only [hlow, hhigh, decide_false, decide_true, Bool.false_or,
      Bool.or_true, ite_true]
    rfl
  simp only [hlow, hhigh, hnumZero, hdenZero, decide_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  exact finish_eq_spec fmt hwidth sign _ _ hquotient
    (NativeWordQuotient.roundedMantissa_bounds fmt num den hnum hden hnumFit).1 _
    (not_lt.mp hlow)

/-- Restoring division refines the finite kernel for every descriptor within its word capacity. -/
theorem divNormal_refines_of_storage {fmt : FloatFormat}
    (heligible : NativeSmallWord.StorageEligible fmt)
    (x y result : Model fmt)
    (hresult : divNormal? x y = some result) :
    FiniteKernel.div? x y = some result := by
  rcases heligible with ⟨hieee, hwidth⟩
  rcases NativeNormalPair.view_of_success hwidth x y
      (fun sign xExponent yExponent xMantissa yMantissa =>
        roundNormalNative? fmt sign xMantissa yMantissa
          (Int.ofNat (xExponent - 1).toNat -
            Int.ofNat (yExponent - 1).toNat))
      result (by simpa [divNormal?] using hresult) with
    ⟨view, hround⟩
  let exponent :=
    Int.ofNat (view.xExponent - 1).toNat -
      Int.ofNat (view.yExponent - 1).toNat
  have hround' :
      roundNormalNative? fmt view.sign view.xMantissa
          view.yMantissa exponent =
        some result := by
    simpa [exponent] using hround
  have hxMantissaNatNe := view.xMantissa_toNat_ne_zero
  have hyMantissaNatNe := view.yMantissa_toNat_ne_zero
  have hxMantissaNe : view.xMantissa ≠ 0 := fun h => hxMantissaNatNe (by simp [h])
  have hyMantissaNe : view.yMantissa ≠ 0 := fun h => hyMantissaNatNe (by simp [h])
  have hspec :
      FiniteQuotientRound.normalSpec? fmt view.sign
          view.xMantissa.toNat view.yMantissa.toNat exponent =
        some result := by
    rw [← roundNormalNative_eq_spec fmt hwidth
      view.sign view.xMantissa view.yMantissa exponent
      hxMantissaNe hyMantissaNe
      view.xMantissa_bounds.2 view.yMantissa_bounds.2]
    exact hround'
  have hrounded :=
    NativeWordQuotient.roundRatScaled_eq_of_normalSpec fmt hieee view.sign view.xMantissa
      view.yMantissa exponent hyMantissaNe view.xMantissa_bounds.2 result hspec
  unfold FiniteKernel.div?
  rw [view.decode_x, view.decode_y]
  unfold FiniteKernel.divComponents
  simp only [beq_iff_eq, hxMantissaNatNe, hyMantissaNatNe, ite_false]
  have hscale (field : UInt64) (hfield : 0 < field.toNat) :
      FiniteKernel.scale field.toNat = (field - 1).toNat := by
    unfold FiniteKernel.scale
    simp only [beq_iff_eq, hfield.ne', ite_false]
    exact (UInt64.toNat_sub_of_le field 1 (UInt64.le_iff_toNat_le.mpr hfield)).symm
  rw [hscale _ view.xExponent_bounds.1, hscale _ view.yExponent_bounds.1]
  rw [← view.sign_eq]
  change some (Model.roundRatScaled fmt view.sign
    view.xMantissa.toNat view.yMantissa.toNat exponent) = some result
  exact congrArg some hrounded.symm

/-- Under `NativeSmallWord.Eligible`, an accepted `divNormal?` result equals `FiniteKernel.div?`'s
result on the same operands. -/
theorem divNormal_refines {fmt : FloatFormat}
    (heligible : NativeSmallWord.Eligible fmt)
    (x y result : Model fmt)
    (hresult : divNormal? x y = some result) :
    FiniteKernel.div? x y = some result :=
  divNormal_refines_of_storage ⟨heligible.1, heligible.2.1⟩ x y result hresult

end Model.NativeSmallWordDiv
end FloatLib.Floats.Formats.BinaryInterchange
