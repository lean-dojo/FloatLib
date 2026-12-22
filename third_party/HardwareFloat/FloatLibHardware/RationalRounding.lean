/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLibHardware.DyadicRounding
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Scaling
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Directed.Runtime

import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Internal
import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Bounds
import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Packing.Branches
import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Packing.Grid
import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Packing.Internal
import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.RoundingSemantics.Executable
import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.RoundingSemantics.Value
import FloatLib.Floats.Formats.BinaryInterchange.KernelPath.Div
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Rounding an exact rational, out of range too

FloatLib rounds the exact quotient of two finite operands with `Internal.Directed.roundRatScaled`.
`roundRatScaled_roundsTo` says that this meets the contract `RoundsTo` in each of the six modes, as
`roundDyadic_roundsTo_of_isIEEE` does for a dyadic.
-/

@[expose] public section

namespace FloatLib.HardwareFloat

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model
open FloatLib.Floats.Formats
open FloatLib.Numerics.RationalBinary (floorLog2 scaleByPowerOfTwo)

variable {fmt : FloatFormat}

/-- Rounding a positive rational down or up is the floor or the ceiling of its quotient on the grid
of its binade. -/
theorem roundAt_scaledRat_directed (fmt : FloatFormat) (up : Bool) {n d : ℕ} (e : ℤ) (hn : n ≠ 0)
    (hd : d ≠ 0) :
    roundAt fmt (scaledRatToReal n d e) (if up then .up else .down) =
      (roundQuotDirected up
        (scaleByPowerOfTwo n d (e - fexpOf fmt (floorLog2 n d + e + 1))).1
        (scaleByPowerOfTwo n d (e - fexpOf fmt (floorLog2 n d + e + 1))).2 : ℝ) *
        bpow (fexpOf fmt (floorLog2 n d + e + 1)) := by
  have hc := cexp_signedScaledRatToReal fmt false n d e hn hd
  have hs := scaledMantissa_signedScaledRatToReal fmt false n d e
  simp only [signedScaledRatToReal, Bool.false_eq_true, ite_false] at hc hs
  rw [roundAt_eq_round]
  unfold Flocq.round Flocq.toReal
  simp only [hc, hs]
  generalize scaleByPowerOfTwo n d _ = scaled
  refine congrArg (· * _) ?_
  cases up
  · have hfloor : ⌊(scaled.1 : ℝ) / (scaled.2 : ℝ)⌋ = ((scaled.1 / scaled.2 : ℕ) : ℤ) := by
      rw [← Int.natCast_floor_eq_floor (by positivity), Nat.floor_div_eq_div]
    simp only [roundQuotDirected, Flocq.roundingFunction, Flocq.floorRound, hfloor,
      Bool.false_eq_true, ite_false, Int.cast_natCast]
  · have hceil := ceil_div_eq_roundQuotient_up scaled.1 scaled.2
    simp [roundQuotDirected, Flocq.roundingFunction, Flocq.ceilRound, hceil]

/-- Directed packing of a nonzero rational keeps the sign bit it is given. -/
theorem signBit_roundRatMagnitudeDirectedScaled (h : fmt.isIEEE = true) (up sign : Bool) (n : ℕ)
    {d : ℕ} (e : ℤ) (hd : d ≠ 0) :
    signBit (roundRatMagnitudeDirectedScaled fmt up sign n d e) = sign := by
  have hsigned := FloatFormat.supportsSignedZero_eq_true_of_isIEEE fmt h
  have hzero : signBit (zero fmt sign) = sign := by cases sign <;> simp [h]
  have hover := AlgebraicRounding.signBit_directedOverflow hsigned sign up
  unfold roundRatMagnitudeDirectedScaled packRoundedSubnormal packRoundedNormal
  dsimp only
  split_ifs <;> first
    | exact hzero
    | exact hover
    | exact absurd ‹(d == 0) = true› (by simpa using hd)
    | simp_all [posMinSubnormal_eq_ofFields, negMinSubnormal_eq_ofFields]

/-- Rounding a positive rational magnitude down or up meets the contract. -/
theorem roundRatMagnitude_roundsTo (h : fmt.isIEEE = true) (up : Bool) {n d : ℕ} (e : ℤ)
    (hn : n ≠ 0) (hd : d ≠ 0) :
    RoundsTo fmt (if up then .up else .down) (scaledRatToReal n d e) false
      (roundRatMagnitudeDirectedScaled fmt up false n d e) := by
  have hround := roundAt_scaledRat_directed fmt up e hn hd
  have hbounds := scaledRatToReal_floorLog2_bounds n d e hn hd
  have hmax := toReal_posMaxFinite_lt_bpow fmt
  have hnonneg : 0 ≤ roundAt fmt (scaledRatToReal n d e) (if up then .up else .down) := by
    rw [hround]; exact mul_nonneg (Nat.cast_nonneg _) (Flocq.bpow.pos _ _).le
  have hmode :
      (if up then IEEERoundingMode.up else .down).overflowRoundsMagnitudeUp false = up := by
    cases up <;> rfl
  suffices hcases :
      (isFinite (roundRatMagnitudeDirectedScaled fmt up false n d e) = true ∧
        toReal (roundRatMagnitudeDirectedScaled fmt up false n d e) =
          roundAt fmt (scaledRatToReal n d e) (if up then .up else .down)) ∨
      (roundRatMagnitudeDirectedScaled fmt up false n d e = directedOverflow fmt false up ∧
        toReal (posMaxFinite fmt) <
          roundAt fmt (scaledRatToReal n d e) (if up then .up else .down)) by
    refine ⟨fun hin => ?_, fun hover => ?_,
      fun _ => signBit_roundRatMagnitudeDirectedScaled h up false n e hd⟩
    · rcases hcases with hfin | ⟨-, hbeyond⟩
      · exact hfin
      · rw [abs_of_nonneg hnonneg] at hin
        exact absurd hbeyond (not_lt.mpr hin)
    · rcases hcases with ⟨hfin, hvalue⟩ | ⟨hdir, -⟩
      · exact absurd (hvalue ▸ abs_toReal_le_posMaxFinite_of_isFinite _ hfin) (not_le.mpr hover)
      · rw [hdir, hmode]
  by_cases hlow : floorLog2 n d + e < fmt.minNormalExponent
  · -- Below the normal range the grid is that of the subnormal numbers.
    have hexp := fexpOf_total_eq_minSubnormal fmt _ hlow
    have halign : e - fmt.minSubnormalExponent = e + Int.ofNat fmt.subnormalAlignExp := by
      have := subnormalAlignExp_add_minSubnormalExponent fmt
      omega
    rw [hexp, halign] at hround
    left
    by_cases htiny : floorLog2 n d + e < fmt.minSubnormalExponent
    · have hpow : bpow (floorLog2 n d + e + 1) ≤ bpow fmt.minSubnormalExponent :=
        bpow_le_bpow_of_le (by omega)
      have hratio := scaleByPowerOfTwo_real n d (e + Int.ofNat fmt.subnormalAlignExp)
      have hgrid := scaledRatToReal_subnormal_grid fmt n d e
      have hsnd := Numerics.RationalBinary.scaleByPowerOfTwo_snd_ne_zero n d
        (e + Int.ofNat fmt.subnormalAlignExp) hd
      have hunit : (0 : ℝ) < bpow fmt.minSubnormalExponent := Flocq.bpow.pos _ _
      have hpos := scaledRatToReal_pos n d (e + Int.ofNat fmt.subnormalAlignExp) hn hd
      generalize scaleByPowerOfTwo n d (e + Int.ofNat fmt.subnormalAlignExp) = scaled at *
      have hsnd' : (0 : ℝ) < scaled.2 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hsnd)
      have hlt : scaled.1 < scaled.2 := by
        have hone : (scaled.1 : ℝ) / scaled.2 < 1 := by
          rw [hratio]
          refine lt_of_mul_lt_mul_right ?_ hunit.le
          rw [hgrid, one_mul]
          exact hbounds.2.trans_le hpow
        rw [div_lt_one hsnd'] at hone
        exact_mod_cast hone
      have hfst : scaled.1 ≠ 0 := fun h0 => by
        rw [h0, Nat.cast_zero, zero_div] at hratio
        exact hpos.ne hratio
      rw [roundRatMagnitudeDirectedScaled_pos_eq_underflow fmt up n d e hn hd htiny, hround,
        KernelPath.roundQuotDirected_tiny up hfst hlt]
      cases up
      · exact ⟨isFinite_eq_true_of_isZero_eq_true _ (isZero_zero fmt false), by simp⟩
      · exact ⟨isFinite_posMinSubnormal fmt, by simp⟩
    · have hm := roundQuotDirected_subnormal_bounds fmt up n d e hn hd (not_lt.mp htiny) hlow
      have hvalue := toReal_roundSubnormalUp fmt _ (Nat.one_le_iff_ne_zero.mp hm.1) hm.2
      rw [ite_eq_right (Nat.one_le_iff_ne_zero.mp hm.1)] at hvalue
      have hpack := roundRatMagnitudeDirectedScaled_pos_eq_subnormal fmt up n d e hn hd
        (not_lt.mp htiny) hlow
      rw [hround]
      refine ⟨?_, (congrArg toReal hpack).trans hvalue⟩
      rw [hpack]
      split_ifs
      · exact Packing.Internal.isFinite_ofFields_minNormal fmt
      · exact Packing.Internal.isFinite_ofFields_subnormal fmt h _
  · have hnormal := not_lt.mp hlow
    have hexp := fexpOf_total_eq_normal fmt _ hnormal
    have hshift : e - (floorLog2 n d + e - Int.ofNat fmt.fracWidth) =
        Int.ofNat fmt.fracWidth - floorLog2 n d := by omega
    rw [hexp, hshift] at hround
    have hm := roundQuotDirected_normal_bounds fmt up n d hn hd
    dsimp only at hm
    have hcarryValue := Directed.Internal.normalizationCarry_value fmt (floorLog2 n d + e)
    have hunit : (0 : ℝ) < bpow (floorLog2 n d + e - Int.ofNat fmt.fracWidth) :=
      Flocq.bpow.pos _ _
    have hpowSelf (k : ℤ) : (pow2 fmt.fracWidth : ℝ) * bpow (k - Int.ofNat fmt.fracWidth) =
        bpow k := by
      rw [← bpow_ofNat, ← bpow_add]; congr 1; omega
    by_cases hover : fmt.maxNormalExponent < floorLog2 n d + e
    · right
      refine ⟨roundRatMagnitudeDirectedScaled_pos_eq_overflow fmt up n d e hn hd hover, ?_⟩
      rw [hround]
      calc toReal (posMaxFinite fmt) < bpow (fmt.maxNormalExponent + 1) := hmax
        _ ≤ bpow (floorLog2 n d + e) := bpow_le_bpow_of_le (by omega)
        _ = (pow2 fmt.fracWidth : ℝ) * bpow (floorLog2 n d + e - Int.ofNat fmt.fracWidth) :=
          (hpowSelf _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm.1) hunit.le
    have hmaxExp := not_lt.mp hover
    by_cases hcarry : roundQuotDirected up
        (scaleByPowerOfTwo n d (Int.ofNat fmt.fracWidth - floorLog2 n d)).1
        (scaleByPowerOfTwo n d (Int.ofNat fmt.fracWidth - floorLog2 n d)).2 =
          pow2 (fmt.fracWidth + 1)
    · obtain rfl : up = true := by
        cases up
        · exact absurd hcarry
            (roundQuotDirected_false_normal_lt_pow2_succ fmt n d hn hd).ne
        · rfl
      rw [hcarry, ← hcarryValue, hpowSelf] at hround
      by_cases hcarryMax : fmt.maxNormalExponent < floorLog2 n d + e + 1
      · right
        refine ⟨roundRatMagnitudeDirectedScaled_pos_eq_normal_up_carry_overflow fmt n d e hn hd
          hnormal hmaxExp hcarry hcarryMax, ?_⟩
        rw [hround]
        exact hmax.trans_le (bpow_le_bpow_of_le (by omega))
      · left
        have hfinite := Directed.Internal.isFinite_ofFields_normalized fmt h (pow2 fmt.fracWidth)
          _ (not_lt.mp hcarryMax)
        have hvalue := toReal_ofFields_normalized fmt (pow2 fmt.fracWidth) _ le_rfl
          (pow2_lt_pow2_succ fmt.fracWidth) (by omega) (not_lt.mp hcarryMax) hfinite
        rw [Nat.sub_self] at hfinite hvalue
        rw [roundRatMagnitudeDirectedScaled_pos_eq_normal_up_carry fmt n d e hn hd hnormal hcarry
          (not_lt.mp hcarryMax), hround]
        exact ⟨hfinite, hvalue.trans (hpowSelf _)⟩
    · left
      have hfinite (m : ℕ) := Directed.Internal.isFinite_ofFields_normalized fmt h m _ hmaxExp
      have hvalue := toReal_ofFields_normalized fmt _ _ hm.1 (lt_of_le_of_ne hm.2 hcarry) hnormal
        hmaxExp (hfinite _)
      rw [hround]
      cases up
      · rw [roundRatMagnitudeDirectedScaled_pos_eq_normal_down fmt n d e h hn hd hnormal hmaxExp]
        exact ⟨hfinite _, hvalue⟩
      · rw [roundRatMagnitudeDirectedScaled_pos_eq_normal_up_no_carry fmt n d e h hn hd hnormal
          hmaxExp hcarry]
        exact ⟨hfinite _, hvalue⟩

/-- The contract for a magnitude, rounded down or up by the sign, gives the contract for the signed
number in a directed mode. -/
theorem roundsTo_signed (h : fmt.isIEEE = true) {mode : IEEERoundingMode} (hn : mode ≠ .nearest)
    (ha : mode ≠ .nearestAway) (sign : Bool) {t : ℝ} (ht : 0 ≤ t) {r : Model fmt}
    (hr : RoundsTo fmt (if mode.roundsAwayFromZero sign then .up else .down) t false r) :
    RoundsTo fmt mode (if sign then -t else t) sign (if sign then neg r else r) := by
  have hround := roundAt_signed fmt hn ha sign ht
  have hupmode : mode.overflowRoundsMagnitudeUp sign = mode.roundsAwayFromZero sign := by
    cases mode <;> simp_all [IEEERoundingMode.overflowRoundsMagnitudeUp]
  have hsigned := FloatFormat.supportsSignedZero_eq_true_of_isIEEE fmt h
  generalize mode.roundsAwayFromZero sign = up at *
  have hupmode' :
      (if up then IEEERoundingMode.up else .down).overflowRoundsMagnitudeUp false = up := by
    cases up <;> rfl
  have hrange : |roundAt fmt (if sign then -t else t) mode| =
      |roundAt fmt t (if up then .up else .down)| := by
    rw [hround]; cases sign <;> cases up <;> simp
  refine ⟨fun hin => ?_, fun hover => ?_, fun hz => ?_⟩
  · obtain ⟨hfin, hvalue⟩ := hr.finite (hrange ▸ hin)
    rw [hround]
    cases sign
    · refine ⟨hfin, hvalue.trans ?_⟩; cases up <;> rfl
    · refine ⟨(isFinite_neg r).trans hfin, (toReal_neg r hfin).trans ?_⟩
      rw [hvalue]; cases up <;> rfl
  · have hdir := hr.overflow (hrange ▸ hover)
    rw [hupmode'] at hdir
    rw [hupmode]
    cases sign
    · exact hdir
    · simp only [ite_true, hdir, directedOverflow]
      cases up
      · simp
      · simp [nativeOverflow_true_eq_neg_false]
  · have hsignBit := hr.signBit hz
    cases sign
    · exact hsignBit
    · simp [signBit_neg, hsigned, hsignBit]

/-- The contract for directed rounding of a signed rational. -/
theorem roundRatMagnitude_roundsTo_signed (h : fmt.isIEEE = true) {mode : IEEERoundingMode}
    (hn : mode ≠ .nearest) (ha : mode ≠ .nearestAway) (sign : Bool) {n d : ℕ} (e : ℤ)
    (hn0 : n ≠ 0) (hd : d ≠ 0) :
    RoundsTo fmt mode (signedScaledRatToReal sign n d e) sign
      (roundRatMagnitudeDirectedScaled fmt (mode.roundsAwayFromZero sign) sign n d e) := by
  have hr := roundsTo_signed h hn ha sign (scaledRatToReal_nonneg n d e)
    (roundRatMagnitude_roundsTo h (mode.roundsAwayFromZero sign) e hn0 hd)
  cases sign
  · exact hr
  · rw [roundRatMagnitudeDirectedScaled_neg fmt _ n d e h hd]
    exact hr

/-- The contract for nearest-even rounding of a rational. -/
theorem roundRatScaled_nearest_roundsTo (h : fmt.isIEEE = true) (sign : Bool) (n : ℕ) {d : ℕ}
    (e : ℤ) (hd : d ≠ 0) :
    RoundsTo fmt .nearest (signedScaledRatToReal sign n d e) sign
      (roundRatScaled fmt sign n d e) := by
  have hcases := roundRatScaled_isFinite_or h sign n d e hd
  refine ⟨fun hin => ?_, fun hover => ?_,
    fun _ => AlgebraicRounding.signBit_roundRatScaled h sign n d e hd⟩
  · rcases hcases with hfin | ⟨-, hbeyond⟩
    · exact ⟨hfin, toReal_roundRatScaled_eq_roundAt fmt sign n d e h hfin⟩
    · exact absurd ((toReal_posMaxFinite_lt_bpow fmt).trans_le hbeyond) (not_lt.mpr hin)
  · rcases hcases with hfin | ⟨hdir, -⟩
    · have hvalue := toReal_roundRatScaled_eq_roundAt fmt sign n d e h hfin
      exact absurd (hvalue ▸ abs_toReal_le_posMaxFinite_of_isFinite _ hfin) (not_le.mpr hover)
    · exact hdir

/-- FloatLib's tie test on a rational finds the halfway points of its grid. -/
theorem fract_scaledMantissa_rational_iff (fmt : FloatFormat) (sign : Bool) {n d : ℕ} (e : ℤ)
    (hn : n ≠ 0) (hd : d ≠ 0) :
    Int.fract (Flocq.scaledMantissa Numerics.binaryRadix (fexpOf fmt)
      (signedScaledRatToReal sign n d e)) = 1 / 2 ↔ rationalIsGridTieScaled fmt n d e = true := by
  have hs := scaledMantissa_signedScaledRatToReal fmt sign n d e
  dsimp only at hs
  have hsnd := Numerics.RationalBinary.scaleByPowerOfTwo_snd_ne_zero n d
    (e - fexpOf fmt (floorLog2 n d + e + 1)) hd
  have hquot (a b : ℕ) (hb : b ≠ 0) : Int.fract ((a : ℝ) / b) = 1 / 2 ↔ 2 * (a % b) = b := by
    have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
    rw [Int.fract_div_natCast_eq_div_natCast_mod, div_eq_div_iff hb'.ne' two_ne_zero, one_mul,
      mul_comm]
    exact_mod_cast Iff.rfl
  have hfract : Int.fract (Flocq.scaledMantissa Numerics.binaryRadix (fexpOf fmt)
      (signedScaledRatToReal sign n d e)) = 1 / 2 ↔
        2 * ((scaleByPowerOfTwo n d (e - fexpOf fmt (floorLog2 n d + e + 1))).1 %
          (scaleByPowerOfTwo n d (e - fexpOf fmt (floorLog2 n d + e + 1))).2) =
            (scaleByPowerOfTwo n d (e - fexpOf fmt (floorLog2 n d + e + 1))).2 := by
    rw [hs, ← hquot _ _ hsnd]
    cases sign
    · rfl
    · simp only [ite_true]
      generalize ((scaleByPowerOfTwo n d _).1 : ℝ) / _ = y
      constructor <;> intro hy
      · have hne : Int.fract (-y) ≠ 0 := by rw [hy]; norm_num
        have hne' : Int.fract y ≠ 0 := fun h0 => hne (Int.fract_neg_eq_zero.mpr h0)
        rw [Int.fract_neg hne'] at hy; linarith
      · rw [Int.fract_neg (by rw [hy]; norm_num), hy]; norm_num
  rw [hfract]
  unfold rationalIsGridTieScaled
  simp only [show (d == 0 || n == 0) = false by simp [hn, hd], Bool.false_eq_true, ite_false]
  by_cases hlow : floorLog2 n d + e < fmt.minNormalExponent
  · have hexp := fexpOf_total_eq_minSubnormal fmt _ hlow
    have halign : e - fmt.minSubnormalExponent = e + Int.ofNat fmt.subnormalAlignExp := by
      have := subnormalAlignExp_add_minSubnormalExponent fmt
      omega
    rw [hexp, halign, ite_eq_left hlow]
    by_cases htiny : floorLog2 n d + e + 1 < fmt.minSubnormalExponent
    · rw [ite_eq_left htiny]
      refine iff_of_false (fun htie => ?_) Bool.false_ne_true
      rw [hexp, halign] at hsnd
      have hhalf := (hquot _ _ hsnd).mpr htie
      rw [scaleByPowerOfTwo_real] at hhalf
      have hbounds := (scaledRatToReal_floorLog2_bounds n d e hn hd).2
      have hgrid := scaledRatToReal_subnormal_grid fmt n d e
      have hunit : (0 : ℝ) < bpow fmt.minSubnormalExponent := Flocq.bpow.pos _ _
      have hpow : 2 * bpow (floorLog2 n d + e + 1) ≤ bpow fmt.minSubnormalExponent := by
        rw [← bpow_one, ← bpow_add]
        exact bpow_le_bpow_of_le (by omega)
      have hsmall : scaledRatToReal n d (e + Int.ofNat fmt.subnormalAlignExp) < 1 / 2 := by
        refine lt_of_mul_lt_mul_right ?_ hunit.le
        rw [hgrid]
        linarith
      rw [Int.fract_eq_self.mpr ⟨scaledRatToReal_nonneg _ _ _, by linarith⟩] at hhalf
      exact hsmall.ne hhalf
    · rw [ite_eq_right htiny, beq_iff_eq]
  · have hnormal := not_lt.mp hlow
    have hmin := (minSubnormalExponent_lt_minNormalExponent fmt).trans_le hnormal
    rw [fexpOf_total_eq_normal fmt _ hnormal, ite_eq_right hlow, ite_eq_right (by omega),
      beq_iff_eq, show e - (floorLog2 n d + e - Int.ofNat fmt.fracWidth) =
        Int.ofNat fmt.fracWidth - floorLog2 n d by omega]

/--
**Rounding a nonzero rational meets the contract of one rounding** in each of the six modes of
FloatLib, in and out of range.
-/
theorem roundRatScaled_roundsTo (h : fmt.isIEEE = true) (mode : IEEERoundingMode) (sign : Bool)
    {n d : ℕ} (e : ℤ) (hn0 : n ≠ 0) (hd : d ≠ 0) :
    RoundsTo fmt mode (signedScaledRatToReal sign n d e) sign
      (Internal.Directed.roundRatScaled fmt mode sign n d e) := by
  by_cases hn : mode = .nearest
  · subst hn; exact roundRatScaled_nearest_roundsTo h sign n e hd
  by_cases ha : mode = .nearestAway
  · subst ha
    change RoundsTo fmt .nearestAway _ sign (roundRatNearestAwayScaled fmt sign n d e)
    unfold roundRatNearestAwayScaled
    have hhalf := fract_scaledMantissa_rational_iff fmt sign e hn0 hd
    by_cases htie : rationalIsGridTieScaled fmt n d e = true
    · rw [ite_eq_left htie]
      exact roundsTo_congr
        (roundRatMagnitude_roundsTo_signed h (mode := .away) (by decide) (by decide) sign e hn0 hd)
        (Flocq.round_congr (Flocq.nearestChoice_tieAway_eq_awayRound_of_fract_eq_half
          (hhalf.mpr htie)).symm) rfl
    · rw [ite_eq_right htie]
      exact roundsTo_congr (roundRatScaled_nearest_roundsTo h sign n e hd)
        (Flocq.round_congr ((Flocq.nearestChoice_eq_of_fract_ne_half Flocq.nearestAwayChoice
          Flocq.nearestEvenChoice fun hf => htie (hhalf.mp hf)).trans
            (Flocq.nearestChoice_even_eq _)).symm) rfl
  · have hr := roundRatMagnitude_roundsTo_signed h hn ha sign e hn0 hd
    cases mode <;> first | exact absurd rfl hn | exact absurd rfl ha | exact hr

end FloatLib.HardwareFloat
