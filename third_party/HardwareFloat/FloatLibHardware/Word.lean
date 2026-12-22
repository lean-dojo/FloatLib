/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLibHardware.DyadicRounding
public import FloatLibHardware.Rounding
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Finiteness

/-!
# The rounded words agree

`encode_round_eq_of_roundsTo`: a FloatLib word that meets the contract `RoundsTo` of a nonzero
rational is the word to which lean-hardware-float rounds that rational, overflow included.
-/

@[expose] public section

namespace FloatLib.HardwareFloat

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model (IEEERoundingMode RoundsTo)
open FloatLib.Floats.Formats

variable {fmt : FloatFormat}

/-- An IEEE format with two fraction bits is well formed for lean-hardware-float. -/
theorem wf_hardwareFormat (hfrac : 2 ≤ fmt.fracWidth) : (hardwareFormat fmt).WF :=
  ⟨fmt.expWidth_ge_two, Nat.succ_le_succ hfrac⟩

/-- The largest finite values agree. -/
theorem maxFiniteRat_hardwareFormat (h : fmt.isIEEE = true) :
    (((hardwareFormat fmt).maxFiniteRat : ℚ) : ℝ) = Model.toReal (Model.posMaxFinite fmt) := by
  rw [Model.toReal_posMaxFinite_ieee fmt h]
  unfold IEEEFloat.Format.maxFiniteRat
  refine (Rat.cast_mul _ _).trans (congrArg₂ _ ?_ ?_)
  · rw [Model.pow2_eq_two_pow]
    exact Rat.cast_natCast _
  · rw [Model.bpow, Flocq.bpow_binaryRadix]
    exact (Rat.cast_zpow (α := ℝ) 2 _).trans (by norm_num; rfl)

/-- Two finite words of lean-hardware-float with one value and one sign are equal. -/
theorem encode_eq_toHardware (h : fmt.isIEEE = true) (hfrac : 2 ≤ fmt.fracWidth)
    {v : IEEEFloat.Value (hardwareFormat fmt)} {q : ℚ} {r : Model fmt} (hv : v.Valid)
    (hq : v.toRat? = some q) (hr : Model.isFinite r = true) (hreal : Model.toReal r = (q : ℝ))
    (hsign : v.sign = Model.signBit r) : IEEEFloat.encode v = toHardware r := by
  have hrat : (toHardware r).toRat? = some q := by
    rw [toRat?_toHardware h]
    obtain ⟨d, hd⟩ := Model.exists_toDyadic?_of_isFinite hr
    rw [Model.toReal_eq, hd] at hreal
    simp only [Model.toRat?, hd, Option.map_some, Option.some.injEq]
    exact_mod_cast (Rat.cast_injective (α := ℝ) (by simpa using hreal))
  have hvalue : v = IEEEFloat.decode (toHardware r) := by
    refine IEEEFloat.Value.eq_of_toRat?_eq (wf_hardwareFormat hfrac) hv ?_ hq hrat ?_
    · exact IEEEFloat.decode_valid _
    · rw [hsign, decode_toHardware]
      split_ifs <;> rfl
  rw [hvalue, IEEEFloat.encode_decode]

/-- The zeros agree. -/
theorem encode_zero (h : fmt.isIEEE = true) (s : Bool) :
    IEEEFloat.encode (IEEEFloat.Value.zero (f := hardwareFormat fmt) s) =
      toHardware (Model.zero fmt s) := by
  rw [← IEEEFloat.encode_decode (toHardware (Model.zero fmt s)), decode_toHardware]
  have hz : Model.isZero (Model.zero fmt s) = true := by simp
  have hs : Model.signBit (Model.zero fmt s) = s := by cases s <;> simp [h]
  simp only [Model.isZero, FloatFormat.encoding_eq_ieee_of_isIEEE fmt h, Model.IEEE.isZero,
    Bool.and_eq_true, beq_iff_eq] at hz
  rw [hz.1, hz.2, hs, ite_eq_right fmt.expAllOnesNat_pos.ne]
  rfl

/-- The infinities agree. -/
theorem encode_inf (h : fmt.isIEEE = true) (s : Bool) :
    IEEEFloat.encode (IEEEFloat.Value.inf (f := hardwareFormat fmt) s) =
      toHardware (Model.nativeOverflow fmt s) := by
  rw [← IEEEFloat.encode_decode (toHardware (Model.nativeOverflow fmt s)), decode_toHardware]
  have hi : Model.isInfinite (Model.nativeOverflow fmt s) = true := by
    have hinf : fmt.supportsInfinity = true := by
      simp [FloatFormat.supportsInfinity, FloatFormat.encoding_eq_ieee_of_isIEEE fmt h]
    cases s <;> simp [h, hinf]
  have hs : Model.signBit (Model.nativeOverflow fmt s) = s := by cases s <;> simp [h]
  simp only [Model.isInfinite, FloatFormat.encoding_eq_ieee_of_isIEEE fmt h,
    Model.IEEE.isInfinite, Bool.and_eq_true, beq_iff_eq] at hi
  rw [hi.1, hi.2, hs]
  simp

/-- The overflow results of the two libraries agree. -/
theorem encode_overflowValue (h : fmt.isIEEE = true) (hfrac : 2 ≤ fmt.fracWidth)
    {mode : IEEERoundingMode} {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? mode = some rm)
    (sign : Bool) :
    IEEEFloat.encode (IEEEFloat.overflowValue (hardwareFormat fmt) rm sign) =
      toHardware (Model.directedOverflow fmt sign (mode.overflowRoundsMagnitudeUp sign)) := by
  have hinf := encode_inf h
  have hmax (s : Bool) :
      IEEEFloat.encode (IEEEFloat.Value.maxFinite (hardwareFormat fmt) s) =
        toHardware (Model.maxFinite fmt s) := by
    refine encode_eq_toHardware h hfrac (IEEEFloat.maxFinite_valid (wf_hardwareFormat hfrac) s)
      (IEEEFloat.maxFinite_toRat? (wf_hardwareFormat hfrac) s) (by simp) ?_ (by simp; rfl)
    rw [Model.toReal_maxFinite, ← maxFiniteRat_hardwareFormat h]
    cases s <;> simp [IEEEFloat.Value.signRat]
  cases mode <;> simp only [hardwareMode?, Option.some.injEq, reduceCtorEq] at hm <;> subst hm <;>
    cases sign <;>
    simp [IEEEFloat.overflowValue, Model.directedOverflow, hinf, hmax,
      IEEERoundingMode.overflowRoundsMagnitudeUp, IEEERoundingMode.roundsAwayFromZero,
      -Model.nativeOverflow_eq_signedInf_of_isIEEE]

/-- The magnitudes to which the two libraries round a nonzero rational agree. -/
theorem abs_roundAt_eq_rmag (h : fmt.isIEEE = true) {mode : IEEERoundingMode}
    {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? mode = some rm) {q : ℚ} (hq : q ≠ 0) :
    |Model.roundAt fmt (q : ℝ) mode| =
      ((IEEEFloat.Grid.rmag (hardwareFormat fmt) rm (decide (q < 0)) q.abs : ℚ) : ℝ) := by
  have hpos : 0 ≤ IEEEFloat.Grid.rmag (hardwareFormat fmt) rm (decide (q < 0)) q.abs :=
    IEEEFloat.Grid.rmag_nonneg _ _
  rw [← signRat_mul_rmag_eq_roundAt h hm hq, ← Rat.cast_abs, abs_mul, abs_of_nonneg hpos]
  cases decide (q < 0) <;> simp [IEEEFloat.Value.signRat]

/--
**The rounded words agree.** A word that meets FloatLib's contract of rounding the nonzero
rational `q` is the word to which lean-hardware-float rounds `q`, in and out of range.
-/
theorem encode_round_eq_of_roundsTo (h : fmt.isIEEE = true) (hfrac : 2 ≤ fmt.fracWidth)
    {mode : IEEERoundingMode} {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? mode = some rm)
    {q : ℚ} (hq : q ≠ 0) {r : Model fmt} (hr : RoundsTo fmt mode (q : ℝ) (decide (q < 0)) r) :
    IEEEFloat.encode (IEEEFloat.round (hardwareFormat fmt) rm q).1 = toHardware r := by
  have hf := wf_hardwareFormat hfrac
  have hround := signRat_mul_rmag_eq_roundAt h hm hq
  have hcases := IEEEFloat.Grid.round_cases hf rm hq
  have habs := abs_roundAt_eq_rmag h hm hq
  by_cases hover : (hardwareFormat fmt).maxFiniteRat <
      IEEEFloat.Grid.rmag (hardwareFormat fmt) rm (decide (q < 0)) q.abs
  · rw [hcases.1 hover, encode_overflowValue h hfrac hm, hr.overflow ?_]
    rw [habs, ← maxFiniteRat_hardwareFormat h]
    exact Rat.cast_lt.mpr hover
  · obtain ⟨be, m, hv, hvalid, hrat, -⟩ := hcases.2 (Rat.not_lt.mp hover)
    have hfin := hr.finite (by
      rw [habs, ← maxFiniteRat_hardwareFormat h]
      exact Rat.cast_le.mpr (Rat.not_lt.mp hover))
    refine encode_eq_toHardware h hfrac (hv ▸ hvalid) hrat hfin.1 (hfin.2.trans hround.symm) ?_
    rw [hv, hr.signBit_of_isIEEE h]
    rfl

end FloatLib.HardwareFloat
