/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLibHardware.Special

import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Division
import FloatLib.Floats.Formats.BinaryInterchange.KernelPath.Reference
import FloatLib.Floats.Formats.BinaryInterchange.Operations.Classification.Predicates
import FloatLib.Floats.Formats.BinaryInterchange.Status.Proof

/-!
# Division

Division agrees on every pair of words. Both libraries round the exact quotient of two finite
operands once; division by zero, zero dividends, infinities and NaNs are compared by cases.
-/

@[expose] public section

namespace FloatLib.HardwareFloat

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model
open FloatLib.Floats.Formats

variable {fmt : FloatFormat}

/-- The outcome of FloatLib's division with an operand that is not finite. -/
theorem div_outcome_of_nonFinite {x y : Model fmt} (hxy : isFinite x = false ∨ isFinite y = false)
    (m : IEEERoundingMode) :
    (Model.div x y (mode := m) (status := true)).value = Model.Spec.divSpecial x y ∧
    (Model.div x y (mode := m) (status := true)).status =
      if isSignaling x || isSignaling y || (!(isNaN x || isNaN y) &&
        (isInfinite x && isInfinite y)) then { invalid := true } else .clear := by
  have hspec : Model.Spec.div x y = Model.Spec.divSpecial x y := by
    rw [← toDyadic?_isSome_eq_isFinite, ← toDyadic?_isSome_eq_isFinite] at hxy
    unfold Model.Spec.div
    cases hx : toDyadic? x <;> cases hy : toDyadic? y <;> simp [hx, hy] at hxy <;> rfl
  rw [← hspec, ← KernelPath.div_of_nonFinite m x y hxy, ← Internal.Status.div_eq,
    ← Internal.Directed.div_eq]
  rw [← toDyadic?_isSome_eq_isFinite, ← toDyadic?_isSome_eq_isFinite] at hxy
  unfold Internal.Status.div
  cases hx : toDyadic? x <;> cases hy : toDyadic? y <;> simp [hx, hy] at hxy <;>
    exact ⟨rfl, rfl⟩

/-- **Division agrees on finite operands**, division by zero included. -/
theorem div_agrees_of_isFinite {P : IEEEFloat.Policy} (hP : Conforms P (hardwareFormat fmt))
    (h : fmt.isIEEE = true) (hfrac : 2 ≤ fmt.fracWidth) {mode : IEEERoundingMode}
    {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? mode = some rm) {x y : Model fmt}
    (hx : isFinite x = true) (hy : isFinite y = true) :
    Agrees P.tininess mode
      (IEEEFloat.Spec.div P (hardwareFormat fmt) rm (toHardware x) (toHardware y))
      (fun m => Model.div x y (mode := m) (status := true)) := by
  obtain ⟨dx, hdx⟩ := exists_toDyadic?_of_isFinite hx
  obtain ⟨dy, hdy⟩ := exists_toDyadic?_of_isFinite hy
  obtain ⟨bx, mx, hcx, hrx, hzx⟩ := decode_of_toDyadic h hdx
  obtain ⟨by', my, hcy, hry, hzy⟩ := decode_of_toDyadic h hdy
  have hnan := hP.lawful.nan2_none _ _ (isNaN_toHardware_of_toDyadic h hdx)
    (isNaN_toHardware_of_toDyadic h hdy)
  have hstatus (m : IEEERoundingMode) : Model.div x y (mode := m) (status := true) =
      Internal.Status.div x y m := (Internal.Status.div_eq x y m).symm
  simp only [hstatus]
  unfold IEEEFloat.Spec.div IEEEFloat.Policy.unpack2 Internal.Status.div
  simp only [hP.flushInput, hnan, hcx, hcy, hzx, hzy, hdx, hdy, denormalFlag_eq, sign_toHardware,
    ← sign_eq_signBit_of_toDyadic?_some hdx, ← sign_eq_signBit_of_toDyadic?_some hdy,
    beq_iff_eq, decide_eq_true_eq]
  by_cases hy0 : dy.significand = 0
  · by_cases hx0 : dx.significand = 0
    · simp only [hy0, hx0, ite_true]
      exact agrees_exact h _ mode (divideByZero := false) (denormal := false) rfl (fun _ => rfl)
        (Or.inl ⟨hP.lawful.defaultNaN_isNaN _ (wf_hardwareFormat hfrac), isNaN_invalidResult h⟩)
    · simp only [hy0, hx0, ite_true, ite_false]
      exact agrees_exact h _ mode (invalid := false) (denormal := false) rfl (fun _ => rfl)
        (Or.inr (encode_inf h _))
  · have hquot : (((IEEEFloat.Value.finite dx.negative bx mx :
        IEEEFloat.Value (hardwareFormat fmt)).rat / (IEEEFloat.Value.finite dy.negative by' my :
        IEEEFloat.Value (hardwareFormat fmt)).rat : ℚ) : ℝ) =
        signedScaledRatToReal (Bool.xor dx.negative dy.negative) dx.significand dy.significand
          (dx.exponent - dy.exponent) := by
      rw [signedScaledRatToReal_eq_div_toReal dx dy, ← hrx, ← hry]; exact Rat.cast_div _ _
    by_cases hx0 : dx.significand = 0
    · have hzero : (IEEEFloat.Value.finite dx.negative bx mx :
          IEEEFloat.Value (hardwareFormat fmt)).rat / (IEEEFloat.Value.finite dy.negative by' my :
          IEEEFloat.Value (hardwareFormat fmt)).rat = 0 := by
        have hrx0 := hrx.trans ((Dyadic.toReal_eq_zero_iff dx).mpr hx0)
        rw [Rat.cast_eq_zero.mp hrx0, Rat.div_def, Rat.zero_mul]
      simp only [hy0, hx0, ite_true, ite_false, hzero, IEEEFloat.Policy.finite]
      exact agrees_exact h _ mode (invalid := false) (divideByZero := false) rfl (fun _ => rfl)
        (Or.inr (encode_zero h _))
    · simp only [hy0, hx0, ite_false]
      have hreal := delivers_rational h (Bool.xor dx.negative dy.negative)
        (dx.exponent - dy.exponent) hx0 hy0
        (op := fun m => rationalRoundingOutcomeScaled fmt m (Bool.xor dx.negative dy.negative)
          dx.significand dy.significand (dx.exponent - dy.exponent)
          (Internal.Directed.roundRatScaled fmt m (Bool.xor dx.negative dy.negative)
            dx.significand dy.significand (dx.exponent - dy.exponent)))
        (fun _ => rfl) (fun _ => rfl)
      rw [← hquot] at hreal
      refine (finite_delivers P hP.flushOutput hP.exactTinyUnderflow h hfrac hm ?_ _).agrees h
        hreal _
      intro hq
      rw [hq, Rat.cast_zero, signedScaledRatToReal_eq_div_toReal] at hquot
      rcases div_eq_zero_iff.mp hquot.symm with h0 | h0
      · exact hx0 ((Dyadic.toReal_eq_zero_iff dx).mp h0)
      · exact hy0 ((Dyadic.toReal_eq_zero_iff dy).mp h0)

/-- **Division agrees** on every pair of words: equal words unless both results are NaNs, and equal
flags. -/
theorem div_agrees {P : IEEEFloat.Policy} (hP : Conforms P (hardwareFormat fmt))
    (h : fmt.isIEEE = true) (hfrac : 2 ≤ fmt.fracWidth) {mode : IEEERoundingMode}
    {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? mode = some rm) (x y : Model fmt) :
    Agrees P.tininess mode
      (IEEEFloat.Spec.div P (hardwareFormat fmt) rm (toHardware x) (toHardware y))
      (fun m => Model.div x y (mode := m) (status := true)) := by
  by_cases hfin : isFinite x = true ∧ isFinite y = true
  · exact div_agrees_of_isFinite hP h hfrac hm hfin.1 hfin.2
  have hxy : isFinite x = false ∨ isFinite y = false := by
    cases hx : isFinite x <;> cases hy : isFinite y <;> simp_all
  have hvalue (m : IEEERoundingMode) := (div_outcome_of_nonFinite hxy m).1
  have hstatus (m : IEEERoundingMode) := (div_outcome_of_nonFinite hxy m).2
  unfold Model.Spec.divSpecial at hvalue
  by_cases hnan : (isNaN x || isNaN y) = true
  · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp
      ((chooseNaN2_isSome_iff x y).mpr (by simpa using hnan))
    refine agrees_nan2 hP h hnan _ mode (fun r hr => ?_) ?_ fun m => ?_
    · unfold IEEEFloat.Spec.div IEEEFloat.Policy.unpack2
      simp only [hP.flushInput, hr]
    · rw [hvalue mode, hn]
      exact isNaN_of_chooseNaN2_eq_some hn
    · rw [hstatus m, hnan]; simp
  have hnan' : isNaN x = false ∧ isNaN y = false := by simpa using hnan
  have hnone := hP.lawful.nan2_none (toHardware x) (toHardware y)
    (by rw [isNaN_toHardware h, hnan'.1]) (by rw [isNaN_toHardware h, hnan'.2])
  simp only [(chooseNaN2_eq_none_iff x y).mpr hnan'] at hvalue
  simp only [isSignaling_eq_false_of_isNaN_eq_false _ hnan'.1,
    isSignaling_eq_false_of_isNaN_eq_false _ hnan'.2, hnan'.1, hnan'.2, Bool.or_false,
    Bool.not_false, Bool.true_and, Bool.false_or] at hstatus
  have hfinite (w : Model fmt) (hw : isNaN w = false) (hi : isInfinite w = false) :
      ∃ s be m, IEEEFloat.decode (toHardware w) = .finite s be m := by
    obtain ⟨d, hd⟩ := exists_toDyadic?_of_isFinite
      (isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false w hw hi)
    obtain ⟨be, m, hc, -, -⟩ := decode_of_toDyadic h hd
    exact ⟨_, be, m, hc⟩
  unfold IEEEFloat.Spec.div IEEEFloat.Policy.unpack2
  simp only [hP.flushInput, hnone, sign_toHardware]
  cases hix : isInfinite x <;> cases hiy : isInfinite y <;>
    simp only [hix, hiy, Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true]
      at hvalue hstatus
  · exact absurd ⟨isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false x hnan'.1 hix,
      isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false y hnan'.2 hiy⟩ hfin
  · obtain ⟨s, be, m, hc⟩ := hfinite x hnan'.1 hix
    simp only [hc, decode_of_isInfinite h hiy, denormalFlag_eq]
    exact agrees_special h _ mode (invalid := false) (hvalue mode) hstatus
      (Or.inr (encode_zero h _))
  · obtain ⟨s, be, m, hc⟩ := hfinite y hnan'.2 hiy
    simp only [hc, decode_of_isInfinite h hix, denormalFlag_eq]
    exact agrees_special h _ mode (invalid := false) (hvalue mode) hstatus
      (Or.inr (encode_inf h _))
  · simp only [decode_of_isInfinite h hix, decode_of_isInfinite h hiy]
    exact agrees_special h _ mode (invalid := true) (denormal := false) (hvalue mode) hstatus
      (Or.inl ⟨hP.lawful.defaultNaN_isNaN _ (wf_hardwareFormat hfrac), isNaN_invalidResult h⟩)

end FloatLib.HardwareFloat
