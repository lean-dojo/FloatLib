/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.RoundingSemantics.Executable

import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SqrtSemantics
import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Bounds
import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Exact

/-!
# Nearest-even rounding of a rational, by its value

`roundRatScaled fmt sign num den exponent` rounds `± (num / den) * 2 ^ exponent` to nearest even.
For an IEEE descriptor the word it returns is determined by the sign and the real value:

* `roundRatScaled_isFinite_or`: the result is finite, or it is the infinity of the sign and the
  unbounded rounding of the value has magnitude at least `2 ^ (emax + 1)`;
* `roundRatScaled_eq_nativeOverflow_of_le`: at or above the overflow threshold
  `2 ^ (emax + 1) - 2 ^ (emax - p)` it is that infinity;
* `eq_of_toReal_eq`: two finite words with one real value, and one sign bit when that value is
  zero, are the same word;
* `roundRatScaled_congr`: so two scaled rationals with one sign bit and one real value round to
  the same word, whatever their numerators, denominators and exponents, a zero, a subnormal
  result and an overflow included.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model

open FloatLib.Floats.Formats.Flocq (nearestEven)

/-- Nearest-even rounding of a scaled rational with a nonzero denominator has the given sign. -/
private theorem signBit_roundRatScaled {fmt : FloatFormat} (hfmt : fmt.isIEEE = true)
    (sign : Bool) (num den : Nat) (exponent : Int) (hden : den ≠ 0) :
    signBit (roundRatScaled fmt sign num den exponent) = sign := by
  rw [roundRatScaled, dite_eq_left_of_eq_true (eq_true hfmt)]
  exact signBit_ieeeRoundRatScaled hfmt sign num den exponent hden

/--
Positive nearest-even rounding of a nonzero scaled rational is finite, or it is `+∞` and the
unbounded rounding of the rational is at least `2 ^ (emax + 1)`.
-/
private theorem roundRatScaled_false_isFinite_or
    (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (num den : Nat) (exponent : Int)
    (hnum : num ≠ 0) (hden : den ≠ 0) :
    isFinite (roundRatScaled fmt false num den exponent) = true ∨
      (roundRatScaled fmt false num den exponent = posInf fmt ∧
        bpow (fmt.maxNormalExponent + 1) ≤ roundAt fmt (scaledRatToReal num den exponent)) := by
  have hbounds := scaledRatToReal_floorLog2_bounds num den exponent hnum hden
  rw [roundRatScaled_false_eq_of_isIEEE fmt num den exponent hfmt hnum hden]
  dsimp only
  split_ifs with hover hunder hsub hzero hfull hcarry hcarryOver
  · refine Or.inr ⟨rfl, ?_⟩
    have hgeneric : roundAt fmt (bpow (fmt.maxNormalExponent + 1)) =
        bpow (fmt.maxNormalExponent + 1) := by
      apply roundAt_of_genericFormat fmt
      apply FloatLib.Floats.Formats.Flocq.genericRepresentable_bpow
      have := minNormalExponent_le_maxNormalExponent fmt
      simp only [fexpOf, FloatLib.Floats.Formats.Flocq.fltExp]
      refine max_le (by omega) ?_
      simp only [FloatFormat.minSubnormalExponent, Int.ofNat_eq_natCast]
      omega
    have hpow : bpow (fmt.maxNormalExponent + 1) ≤
        bpow (Numerics.RationalBinary.floorLog2 num den + exponent) :=
      bpow_le_bpow_of_le (by omega)
    rw [← hgeneric]
    exact roundAt_mono fmt (hpow.trans hbounds.1)
  · exact Or.inl (isFinite_posZero fmt)
  · exact Or.inl (isFinite_posZero fmt)
  · exact Or.inl (isFinite_ofFields_ieee fmt hfmt false 1 0 (FloatFormat.one_lt_expAllOnesNat fmt))
  · exact Or.inl (isFinite_ofFields_ieee fmt hfmt false 0 _ fmt.expAllOnesNat_pos)
  · refine Or.inr ⟨rfl, le_of_eq ?_⟩
    have hmax : Numerics.RationalBinary.floorLog2 num den + exponent = fmt.maxNormalExponent := by
      omega
    have hround := roundAt_scaledRat_eq fmt false num den exponent hden
    have htarget : fexpOf fmt (Numerics.RationalBinary.floorLog2 num den + exponent + 1) =
        fmt.maxNormalExponent - Int.ofNat fmt.fracWidth := by
      rw [hmax]
      exact fexpOf_total_eq_normal fmt _ (minNormalExponent_le_maxNormalExponent fmt)
    have hscaled : Numerics.RationalBinary.scaleByPowerOfTwo num den
          (exponent - (fmt.maxNormalExponent - Int.ofNat fmt.fracWidth)) =
        Numerics.RationalBinary.scaleByPowerOfTwo num den
          (Int.ofNat fmt.fracWidth - Numerics.RationalBinary.floorLog2 num den) := by
      congr 1
      omega
    simp only [Bool.false_eq_true, ite_false] at hround
    rw [htarget, hscaled, hcarry] at hround
    change _ = roundAt fmt (signedScaledRatToReal false num den exponent)
    rw [hround]
    change bpow (fmt.maxNormalExponent + 1) =
      (pow2 (fmt.fracWidth + 1) : Real) * bpow (fmt.maxNormalExponent - Int.ofNat fmt.fracWidth)
    rw [← bpow_ofNat (fmt.fracWidth + 1), ← bpow_add]
    congr 1
    simp only [Int.ofNat_eq_natCast, Int.natCast_add]
    omega
  · exact Or.inl (isFinite_ofFields_ieee fmt hfmt false _ 0
      (Directed.Internal.encodedExponent_lt_expAllOnes_ieee fmt hfmt _ (by omega)))
  · exact Or.inl (isFinite_ofFields_ieee fmt hfmt false _ _
      (Directed.Internal.encodedExponent_lt_expAllOnes_ieee fmt hfmt _ (by omega)))

/-- Nearest-even rounding sends the interval `[N - 1/2, N)` to an even integer `N`. -/
private theorem nearestEven_eq_of_sub_half_le {N : ℤ} (hN : Even N) {s : ℝ}
    (hlow : (N : ℝ) - 1 / 2 ≤ s) (hhigh : s < N) : nearestEven s = N := by
  have hfloor : ⌊s⌋ = N - 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hodd : ¬Even (N - 1) := by
    rw [Int.not_even_iff_odd]
    exact hN.sub_odd odd_one
  unfold nearestEven
  simp only [hfloor, hodd, ite_false]
  push_cast
  split_ifs <;> linarith

/-- At or above the overflow threshold, positive nearest-even rounding of a rational is `+∞`. -/
private theorem roundRatScaled_false_eq_posInf_of_le
    (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (num den : Nat) (exponent : Int)
    (hnum : num ≠ 0) (hden : den ≠ 0)
    (hbound : bpow (fmt.maxNormalExponent + 1) - bpow (fmt.maxNormalExponent - fmt.fracWidth - 1) ≤
      scaledRatToReal num den exponent) :
    roundRatScaled fmt false num den exponent = posInf fmt := by
  have hbounds := scaledRatToReal_floorLog2_bounds num den exponent hnum hden
  by_cases hover : fmt.maxNormalExponent < Numerics.RationalBinary.floorLog2 num den + exponent
  · exact roundRatScaled_false_eq_posInf_of_maxNormal_lt fmt num den exponent hfmt hnum hden hover
  have hf := fmt.fracWidth_pos
  set E := fmt.maxNormalExponent
  set f := fmt.fracWidth
  have hsmall : bpow (E - f - 1) < bpow E :=
    (FloatLib.Floats.Formats.Flocq.bpow_lt_bpow_iff Numerics.binaryRadix _ _).2 (by omega)
  have hsplit : bpow (E + 1) = 2 * bpow E := by rw [bpow_add, bpow_one]; ac_rfl
  have hk : Numerics.RationalBinary.floorLog2 num den + exponent = E := by
    have hlt : bpow E < bpow (Numerics.RationalBinary.floorLog2 num den + exponent + 1) := by
      linarith [hbounds.2]
    have := (FloatLib.Floats.Formats.Flocq.bpow_lt_bpow_iff Numerics.binaryRadix _ _).1 hlt
    omega
  apply roundRatScaled_false_eq_posInf_of_carry fmt num den exponent hfmt hnum hden (by omega) ?_
    (by omega)
  dsimp only
  set sc := Numerics.RationalBinary.scaleByPowerOfTwo num den
    (Int.ofNat f - Numerics.RationalBinary.floorLog2 num den) with hsc
  have hsnd : sc.2 ≠ 0 := Numerics.RationalBinary.scaleByPowerOfTwo_snd_ne_zero num den _ hden
  have hshift : Int.ofNat f - Numerics.RationalBinary.floorLog2 num den =
      exponent + (f - E) := by simp only [Int.ofNat_eq_natCast]; omega
  have hratio : (sc.1 : ℝ) / sc.2 = scaledRatToReal num den exponent * bpow (f - E) := by
    rw [hsc, scaleByPowerOfTwo_real, scaledRatToReal_mul_bpow, hshift]
  have hscale : bpow (E + 1) * bpow (f - E) = 2 ^ (f + 1) := by
    rw [← bpow_add, show E + 1 + (f - E) = ((f + 1 : Nat) : Int) by push_cast; ring, bpow_natCast]
  have hhalf : bpow (E - f - 1) * bpow (f - E) = 1 / 2 := by
    rw [← bpow_add, show E - f - 1 + (f - E) = -1 by omega]
    change FloatLib.Floats.Formats.Flocq.bpow Numerics.binaryRadix (-1) = 1 / 2
    rw [FloatLib.Floats.Formats.Flocq.bpow_binaryRadix]
    norm_num
  have hpos : 0 < bpow (f - E) := bpow_pos _
  have hlow : ((2 ^ (f + 1) : ℤ) : ℝ) - 1 / 2 ≤ (sc.1 : ℝ) / sc.2 := by
    rw [hratio]
    push_cast
    rw [← hscale, ← hhalf, ← sub_mul]
    exact mul_le_mul_of_nonneg_right hbound hpos.le
  have hhigh : (sc.1 : ℝ) / sc.2 < ((2 ^ (f + 1) : ℤ) : ℝ) := by
    rw [hratio]
    push_cast
    rw [← hscale]
    have := hbounds.2
    rw [hk] at this
    exact mul_lt_mul_of_pos_right this hpos
  have hround := nearestEven_eq_of_sub_half_le
    (by rw [Int.even_pow]; exact ⟨even_two, by omega⟩) hlow hhigh
  rw [nearestEven_div_eq_roundQuotientEven _ _ hsnd] at hround
  rw [pow2_eq_two_pow]
  have h : ((Numerics.roundQuotientEven sc.1 sc.2 : Nat) : Int) = ((2 ^ (f + 1) : Nat) : Int) := by
    simpa using hround
  exact_mod_cast h

/-- At or above the overflow threshold, nearest-even rounding of a rational is the signed
infinity. -/
theorem roundRatScaled_eq_nativeOverflow_of_le {fmt : FloatFormat}
    (hfmt : fmt.isIEEE = true) (sign : Bool) (num den : Nat) (exponent : Int) (hden : den ≠ 0)
    (hbound : bpow (fmt.maxNormalExponent + 1) - bpow (fmt.maxNormalExponent - fmt.fracWidth - 1) ≤
      |signedScaledRatToReal sign num den exponent|) :
    roundRatScaled fmt sign num den exponent = nativeOverflow fmt sign := by
  have hnum : num ≠ 0 := by
    rintro rfl
    have hsmall : bpow (fmt.maxNormalExponent - fmt.fracWidth - 1) <
        bpow (fmt.maxNormalExponent + 1) :=
      (FloatLib.Floats.Formats.Flocq.bpow_lt_bpow_iff Numerics.binaryRadix _ _).2 (by omega)
    have hzero : signedScaledRatToReal sign 0 den exponent = 0 := by
      cases sign <;> simp [signedScaledRatToReal, scaledRatToReal]
    rw [hzero, abs_zero] at hbound
    linarith
  rw [abs_signedScaledRatToReal] at hbound
  have h := roundRatScaled_false_eq_posInf_of_le fmt hfmt num den exponent hnum hden hbound
  cases sign
  · simp [h, nativeOverflow_eq_signedInf_of_isIEEE fmt hfmt]
  · simp [roundRatScaled_true_eq_neg_false fmt num den exponent hfmt hden, h,
      nativeOverflow_eq_signedInf_of_isIEEE fmt hfmt]

/--
Nearest-even rounding of a scaled rational is finite, or it is the infinity of its sign and the
unbounded rounding of the rational has magnitude at least `2 ^ (emax + 1)`.
-/
theorem roundRatScaled_isFinite_or {fmt : FloatFormat} (hfmt : fmt.isIEEE = true)
    (sign : Bool) (num den : Nat) (exponent : Int) (hden : den ≠ 0) :
    isFinite (roundRatScaled fmt sign num den exponent) = true ∨
      (roundRatScaled fmt sign num den exponent = nativeOverflow fmt sign ∧
        bpow (fmt.maxNormalExponent + 1) ≤
          |roundAt fmt (signedScaledRatToReal sign num den exponent)|) := by
  by_cases hnum : num = 0
  · subst hnum
    rw [roundRatScaled_num_zero fmt sign den exponent hden]
    exact Or.inl (isFinite_eq_true_of_isZero_eq_true _ (isZero_zero fmt sign))
  have hnonneg : 0 ≤ roundAt fmt (scaledRatToReal num den exponent) := by
    have h := roundAt_mono fmt (show (0 : ℝ) ≤ scaledRatToReal num den exponent by
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (bpow_nonneg _))
    rwa [roundAt_zero] at h
  rcases roundRatScaled_false_isFinite_or fmt hfmt num den exponent hnum hden with h | ⟨h, hb⟩
  · cases sign
    · exact Or.inl h
    · rw [roundRatScaled_true_eq_neg_false fmt num den exponent hfmt hden, isFinite_neg]
      exact Or.inl h
  · right
    cases sign
    · refine ⟨by simp [h, nativeOverflow_eq_signedInf_of_isIEEE fmt hfmt], ?_⟩
      simpa [signedScaledRatToReal, abs_of_nonneg hnonneg] using hb
    · refine ⟨by simp [roundRatScaled_true_eq_neg_false fmt num den exponent hfmt hden, h,
        nativeOverflow_eq_signedInf_of_isIEEE fmt hfmt], ?_⟩
      simpa [signedScaledRatToReal, abs_of_nonneg hnonneg] using hb

/-- Finite values with the same real value, and the same sign when it is zero, are equal. -/
theorem eq_of_toReal_eq {fmt : FloatFormat} {x y : Model fmt} (hx : isFinite x = true)
    (hy : isFinite y = true) (hvalue : toReal x = toReal y)
    (hsign : toReal x = 0 → signBit x = signBit y) : x = y := by
  by_cases hzero : toReal x = 0
  · have hxzero := (isZero_eq_true_iff_toReal_eq_zero x hx).mpr hzero
    have hyzero := (isZero_eq_true_iff_toReal_eq_zero y hy).mpr (hvalue ▸ hzero)
    have hdecode := toDyadic?_eq_zero_of_isZero_eq_true y hyzero
    rw [← hsign hzero] at hdecode
    exact eq_of_toDyadic?_eq_some (toDyadic?_eq_zero_of_isZero_eq_true x hxzero) hdecode
  · exact eq_of_toReal_eq_of_nonzero hvalue hzero

/--
**Nearest-even rounding of a rational depends on its sign and its value only.** For an IEEE
descriptor, two scaled rationals with nonzero denominators, one sign bit and one real value round
to the same word: a zero of that sign, a subnormal or normal value, or the infinity of that sign.
-/
theorem roundRatScaled_congr {fmt : FloatFormat} (hfmt : fmt.isIEEE = true) (sign : Bool)
    {num₁ den₁ num₂ den₂ : Nat} {exponent₁ exponent₂ : Int} (hden₁ : den₁ ≠ 0) (hden₂ : den₂ ≠ 0)
    (hvalue : signedScaledRatToReal sign num₁ den₁ exponent₁ =
      signedScaledRatToReal sign num₂ den₂ exponent₂) :
    roundRatScaled fmt sign num₁ den₁ exponent₁ = roundRatScaled fmt sign num₂ den₂ exponent₂ := by
  have hfinite : ∀ {num den : Nat} {exponent : Int},
      isFinite (roundRatScaled fmt sign num den exponent) = true →
        |roundAt fmt (signedScaledRatToReal sign num den exponent)| <
          bpow (fmt.maxNormalExponent + 1) := fun h => by
    rw [← toReal_roundRatScaled_eq_roundAt fmt sign _ _ _ hfmt h]
    exact lt_of_le_of_lt (abs_toReal_le_posMaxFinite_of_isFinite _ h)
      (toReal_posMaxFinite_lt_bpow fmt)
  rcases roundRatScaled_isFinite_or hfmt sign num₁ den₁ exponent₁ hden₁ with h₁ | ⟨h₁, hbig₁⟩ <;>
    rcases roundRatScaled_isFinite_or hfmt sign num₂ den₂ exponent₂ hden₂ with h₂ | ⟨h₂, hbig₂⟩
  · refine eq_of_toReal_eq h₁ h₂ ?_ fun _ => ?_
    · rw [toReal_roundRatScaled_eq_roundAt fmt sign _ _ _ hfmt h₁,
        toReal_roundRatScaled_eq_roundAt fmt sign _ _ _ hfmt h₂, hvalue]
    · rw [signBit_roundRatScaled hfmt sign _ _ _ hden₁,
        signBit_roundRatScaled hfmt sign _ _ _ hden₂]
  · exact absurd (hvalue ▸ hfinite h₁) (not_lt.mpr hbig₂)
  · exact absurd (hvalue ▸ hfinite h₂) (not_lt.mpr hbig₁)
  · rw [h₁, h₂]

end FloatLib.Floats.Formats.BinaryInterchange.Model
