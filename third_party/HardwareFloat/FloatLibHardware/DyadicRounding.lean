/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rounded
public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Through

/-!
# Rounding an exact dyadic, out of range too

FloatLib rounds the exact sum, difference, product and fused result of finite operands with
`Internal.Directed.roundDyadic`. `roundDyadic_roundsTo_of_isIEEE` says that this meets the contract
`RoundsTo` in each of the six modes: the grid rounding when that is in range, and the overflow
result of the mode otherwise.
-/

@[expose] public section

namespace FloatLib.HardwareFloat

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model
open FloatLib.Floats.Formats

variable {fmt : FloatFormat}

/-- The contract depends on the number and the mode only through the grid rounding and the overflow
result. -/
theorem roundsTo_congr {mode mode' : IEEERoundingMode} {x x' : ℝ} {sign : Bool} {r : Model fmt}
    (h : RoundsTo fmt mode x sign r) (hround : roundAt fmt x mode = roundAt fmt x' mode')
    (hover : mode.overflowRoundsMagnitudeUp sign = mode'.overflowRoundsMagnitudeUp sign) :
    RoundsTo fmt mode' x' sign r where
  finite := by rw [← hround]; exact h.finite
  overflow := by rw [← hround, ← hover]; exact h.overflow
  signBit := h.signBit

/-- A directed mode rounds a signed magnitude up or down, by the sign. -/
theorem roundAt_signed (fmt : FloatFormat) {mode : IEEERoundingMode} (hn : mode ≠ .nearest)
    (ha : mode ≠ .nearestAway) (sign : Bool) {t : ℝ} (ht : 0 ≤ t) :
    roundAt fmt (if sign then -t else t) mode =
      if sign then -roundAt fmt t (if mode.roundsAwayFromZero sign then .up else .down)
      else roundAt fmt t (if mode.roundsAwayFromZero sign then .up else .down) := by
  cases sign with
  | false =>
      simp only [Bool.false_eq_true, ite_false, roundAt_of_nonneg fmt hn ha ht]
      split <;> rfl
  | true =>
      have hneg := roundAt_of_nonneg fmt (mode := mode.negate) (by cases mode <;> simp_all)
        (by cases mode <;> simp_all) ht
      rw [IEEERoundingMode.roundsAwayFromZero_negate, Bool.not_false] at hneg
      simp only [ite_true, roundAt_neg, hneg]
      split <;> rfl

/-- The value of a dyadic is its magnitude with its sign. -/
theorem toReal_dyadic_eq (d : Numerics.Dyadic) :
    d.toReal = if d.negative then -((d.significand : ℝ) * bpow d.exponent)
      else (d.significand : ℝ) * bpow d.exponent := by
  cases hs : d.negative <;>
    simp [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand, hs, bpow,
      Flocq.bpow_binaryRadix]

/-- Beyond the range, rounding a magnitude down gives the largest finite value. -/
theorem roundDyadicPosDown_of_beyond (h : fmt.isIEEE = true) {m : ℕ} {e : ℤ} (hm : m ≠ 0)
    (hbeyond : toReal (posMaxFinite fmt) < (m : ℝ) * bpow e) :
    roundDyadicPosDown fmt m e = posMaxFinite fmt ∧
      toReal (posMaxFinite fmt) ≤ roundAt fmt ((m : ℝ) * bpow e) .down := by
  have hmax : toReal (posMaxFinite fmt) ≤ roundAt fmt ((m : ℝ) * bpow e) .down := by
    have hmono := roundAt_mono fmt hbeyond.le .down
    rwa [roundAt_eq_round, Flocq.round_preserves_generic _ _
      (toReal_genericFormat_of_isFinite _ (isFinite_posMaxFinite fmt))] at hmono
  refine ⟨?_, hmax⟩
  by_cases hlog : fmt.maxNormalExponent < (m.log2 : ℤ) + e
  · exact roundDyadicPosDown_eq_posMaxFinite_of_overflow fmt m e hlog
  · have hvalue := toReal_roundDyadicPosDown_eq_roundAt_of_le_max fmt m e h hm (not_lt.mp hlog)
    have hfinite := isFinite_roundDyadicPosDown fmt m e
    have hle := (le_abs_self _).trans (abs_toReal_le_posMaxFinite_of_isFinite _ hfinite)
    have heq : toReal (roundDyadicPosDown fmt m e) = toReal (posMaxFinite fmt) :=
      le_antisymm hle (hvalue ▸ hmax)
    exact eq_of_toReal_eq_of_nonzero heq (heq ▸ (toReal_posMaxFinite_pos fmt).ne')

/-- Beyond the range, rounding a magnitude up gives infinity. -/
theorem roundDyadicPosUp_of_beyond (h : fmt.isIEEE = true) {m : ℕ} {e : ℤ} (hm : m ≠ 0)
    (hbeyond : toReal (posMaxFinite fmt) < (m : ℝ) * bpow e) :
    roundDyadicPosUp fmt m e = posInf fmt ∧
      toReal (posMaxFinite fmt) < roundAt fmt ((m : ℝ) * bpow e) .up := by
  have hmax : toReal (posMaxFinite fmt) < roundAt fmt ((m : ℝ) * bpow e) .up :=
    hbeyond.trans_le (Flocq.le_round_ceil _)
  refine ⟨?_, hmax⟩
  rcases roundDyadicPosUp_eq_posInf_or_finite_roundAt fmt m e h hm with hinf | ⟨hfinite, hvalue⟩
  · exact hinf
  · have hle := (le_abs_self _).trans (abs_toReal_le_posMaxFinite_of_isFinite _ hfinite)
    exact absurd (hvalue ▸ hle) (not_le.mpr hmax)

/-- Rounding a magnitude down keeps the sign bit it is given. -/
theorem signBit_roundDyadicMagnitudeDown (h : fmt.isIEEE = true) (sign : Bool) (m : ℕ) (e : ℤ) :
    signBit (roundDyadicMagnitudeDown fmt sign m e) = sign := by
  have hzero : signBit (zero fmt sign) = sign := by cases sign <;> simp [h]
  unfold roundDyadicMagnitudeDown
  dsimp only
  split_ifs <;> first | exact hzero | simp

/-- Rounding a magnitude up keeps the sign bit it is given. -/
theorem signBit_roundDyadicMagnitudeUp (h : fmt.isIEEE = true) (sign : Bool) (m : ℕ) (e : ℤ) :
    signBit (roundDyadicMagnitudeUp fmt sign m e) = sign := by
  have hover : signBit (nativeOverflow fmt sign) = sign := by cases sign <;> simp [h]
  unfold roundDyadicMagnitudeUp packRoundedSubnormal packRoundedNormal
  dsimp only
  split_ifs <;> first | exact hover | simp

/-- A directed rounding of a nonzero dyadic rounds its magnitude up or down, by the sign. -/
theorem roundDyadic_eq_magnitude {mode : IEEERoundingMode} (hn : mode ≠ .nearest)
    (ha : mode ≠ .nearestAway) (d : Numerics.Dyadic) (hd : d.significand ≠ 0) :
    Internal.Directed.roundDyadic fmt mode d =
      if mode.roundsAwayFromZero d.negative then
        roundDyadicMagnitudeUp fmt d.negative d.significand d.exponent
      else roundDyadicMagnitudeDown fmt d.negative d.significand d.exponent := by
  cases mode <;> cases hs : d.negative <;>
    simp_all [Internal.Directed.roundDyadic, roundDyadicTowardZero, roundDyadicUp,
      roundDyadicDown, roundDyadicAway, IEEERoundingMode.roundsAwayFromZero]

/-- The contract in the four directed modes. -/
theorem roundDyadic_roundsTo_of_directed (h : fmt.isIEEE = true) {mode : IEEERoundingMode}
    (hn : mode ≠ .nearest) (ha : mode ≠ .nearestAway) (d : Numerics.Dyadic)
    (hd : d.significand ≠ 0) :
    RoundsTo fmt mode d.toReal d.negative (Internal.Directed.roundDyadic fmt mode d) := by
  have hsign : signBit (Internal.Directed.roundDyadic fmt mode d) = d.negative := by
    rw [roundDyadic_eq_magnitude hn ha d hd]
    split_ifs
    · exact signBit_roundDyadicMagnitudeUp h _ _ _
    · exact signBit_roundDyadicMagnitudeDown h _ _ _
  by_cases hrange : |d.toReal| ≤ toReal (posMaxFinite fmt)
  · have hspec := Internal.Directed.roundDyadic_finite_roundAt fmt h mode d hrange
    exact ⟨fun _ => hspec, fun hover => absurd
      (hspec.2 ▸ abs_toReal_le_posMaxFinite_of_isFinite _ hspec.1) (not_le.mpr hover),
      fun _ => hsign⟩
  have hnonneg : 0 ≤ (d.significand : ℝ) * bpow d.exponent :=
    mul_nonneg (Nat.cast_nonneg _) (Flocq.bpow.pos _ _).le
  have hbeyond : toReal (posMaxFinite fmt) < (d.significand : ℝ) * bpow d.exponent := by
    have habs : |d.toReal| = (d.significand : ℝ) * bpow d.exponent := by
      rw [toReal_dyadic_eq]; split_ifs <;> simp [abs_of_nonneg hnonneg]
    exact habs ▸ not_le.mp hrange
  have hdown := roundDyadicPosDown_of_beyond h hd hbeyond
  have hup := roundDyadicPosUp_of_beyond h hd hbeyond
  have hmaxpos := toReal_posMaxFinite_pos fmt
  have hround := roundAt_signed fmt hn ha d.negative hnonneg
  rw [← toReal_dyadic_eq] at hround
  have hupmode :
      mode.overflowRoundsMagnitudeUp d.negative = mode.roundsAwayFromZero d.negative := by
    cases mode <;> simp_all [IEEERoundingMode.overflowRoundsMagnitudeUp]
  have hsigned : fmt.supportsSignedZero = true :=
    FloatFormat.supportsSignedZero_eq_true_of_isIEEE fmt h
  by_cases haway : mode.roundsAwayFromZero d.negative = true
  · simp only [haway, ite_true] at hround
    have habs : |roundAt fmt d.toReal mode| =
        roundAt fmt ((d.significand : ℝ) * bpow d.exponent) .up := by
      rw [hround]
      split_ifs <;> simp [abs_of_pos (hmaxpos.trans hup.2)]
    refine ⟨fun hle => absurd (habs ▸ hle) (not_le.mpr hup.2), fun _ => ?_, fun _ => hsign⟩
    have hpos : roundDyadicMagnitudeUp fmt false d.significand d.exponent = posInf fmt := hup.1
    rw [roundDyadic_eq_magnitude hn ha d hd, hupmode, haway]
    simp only [ite_true, directedOverflow]
    cases d.negative
    · simp [hpos, h]
    · rw [roundDyadicMagnitudeUp_true_eq_neg_false fmt _ _ hsigned, hpos,
        nativeOverflow_true_eq_neg_false]
      simp [h]
  · rw [Bool.not_eq_true] at haway
    simp only [haway, Bool.false_eq_true, ite_false] at hround
    have hpos : roundDyadicMagnitudeDown fmt false d.significand d.exponent = maxFinite fmt false :=
      hdown.1
    have hvalue : Internal.Directed.roundDyadic fmt mode d = maxFinite fmt d.negative := by
      rw [roundDyadic_eq_magnitude hn ha d hd, haway]
      simp only [Bool.false_eq_true, ite_false]
      cases d.negative
      · exact hpos
      · rw [roundDyadicMagnitudeDown_true_eq_neg_false, hpos, neg_maxFinite, Bool.not_false]
    have habs : |roundAt fmt d.toReal mode| =
        roundAt fmt ((d.significand : ℝ) * bpow d.exponent) .down := by
      rw [hround]
      split_ifs <;> simp [abs_of_pos (hmaxpos.trans_le hdown.2)]
    refine ⟨fun hle => ?_, fun _ => ?_, fun _ => hsign⟩
    · have heq := le_antisymm (habs ▸ hle) hdown.2
      rw [hvalue]
      refine ⟨by simp, ?_⟩
      rw [hround, heq, toReal_maxFinite]
      split_ifs <;> simp
    · rw [hvalue, hupmode, haway]
      simp [directedOverflow]

/--
**Rounding a nonzero dyadic meets the contract of one rounding** in each of the six modes of
FloatLib, in and out of range.
-/
theorem roundDyadic_roundsTo_of_isIEEE (h : fmt.isIEEE = true) (mode : IEEERoundingMode)
    (d : Numerics.Dyadic) (hd : d.significand ≠ 0) :
    RoundsTo fmt mode d.toReal d.negative (Internal.Directed.roundDyadic fmt mode d) := by
  by_cases hn : mode = .nearest
  · subst hn; exact roundDyadic_roundsTo fmt d
  by_cases ha : mode = .nearestAway
  · subst ha
    change RoundsTo fmt .nearestAway d.toReal d.negative (roundDyadicNearestAway fmt d)
    unfold roundDyadicNearestAway
    by_cases htie : dyadicIsGridTie fmt d = true
    · rw [ite_eq_left htie]
      exact roundsTo_congr
        (roundDyadic_roundsTo_of_directed h (mode := .away) (by decide) (by decide) d hd)
        (Flocq.round_congr (Flocq.nearestChoice_tieAway_eq_awayRound_of_fract_eq_half
          ((fract_scaledMantissa_eq_half_iff fmt d).mpr htie)).symm) rfl
    · rw [ite_eq_right htie]
      exact roundsTo_congr (roundDyadic_roundsTo fmt d)
        (Flocq.round_congr ((Flocq.nearestChoice_eq_of_fract_ne_half Flocq.nearestAwayChoice
          Flocq.nearestEvenChoice fun hhalf =>
            htie ((fract_scaledMantissa_eq_half_iff fmt d).mp hhalf)).trans
              (Flocq.nearestChoice_even_eq _)).symm) rfl
  · exact roundDyadic_roundsTo_of_directed h hn ha d hd

end FloatLib.HardwareFloat
