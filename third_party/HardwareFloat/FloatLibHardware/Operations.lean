/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLibHardware.Policies
public import FloatLibHardware.Status

import FloatLib.Floats.Formats.BinaryInterchange.KernelPath.Reference
import FloatLib.Floats.Formats.BinaryInterchange.Status.Proof

/-!
# The operations agree

The theorems hold for every IEEE format with at least two fraction bits and every policy of
lean-hardware-float that conforms to IEEE 754 in that format (`Conforms`).
-/

@[expose] public section

namespace FloatLib.HardwareFloat

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model
open FloatLib.Floats.Formats

variable {fmt : FloatFormat}

/-- An exact zero is delivered alike, with the sign it is given and no flags. -/
theorem agrees_zero (P : IEEEFloat.Policy) (h : fmt.isIEEE = true) {mode : IEEERoundingMode}
    {rm : IEEEFloat.RoundingMode} {d : Numerics.Dyadic} (hd : d.significand = 0)
    {zs : Bool} (denormal : Bool) {op : IEEERoundingMode → IEEEOutcome fmt}
    (hvalue : (op mode).value = zero fmt zs) (hzero : ∀ m, isZero (op m).value = true)
    (hstatus : ∀ m, (op m).status = dyadicRoundingStatus fmt m d (op m).value) :
    Agrees P.tininess mode ((P.finite (hardwareFormat fmt) rm 0 zs).1,
      (P.finite (hardwareFormat fmt) rm 0 zs).2 ||| { denormal := denormal }) op := by
  have hreal : d.toReal = 0 := (Dyadic.toReal_eq_zero_iff d).mpr hd
  have hclear (m : IEEERoundingMode) : (op m).status = {} := by
    have hfin := isFinite_eq_true_of_isZero_eq_true _ (hzero m)
    have hover := dyadicRoundingOverflows_eq_false_of_abs_toReal_le_posMaxFinite fmt m d
      (by rw [hreal, abs_zero]; exact toReal_posMaxFinite_nonneg fmt)
    obtain ⟨e, he⟩ := exists_toDyadic?_of_isFinite hfin
    have hcmp : cmpDyadic d (finiteDyadic _ hfin) = .eq := by
      rw [cmpDyadic_eq_iff, finiteDyadic_eq_of_toDyadic hfin he, hreal]
      have := (isZero_eq_true_iff_toReal_eq_zero _ hfin).mp (hzero m)
      simpa [toReal_eq, he] using this.symm
    rw [hstatus m]
    unfold dyadicRoundingStatus
    simp [hover, hfin, hcmp]
  have hword := encode_zero h zs
  simp only [IEEEFloat.Policy.finite, ite_true]
  refine ⟨?_, fun _ => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hword, isNaN_toHardware h, hvalue]
  · rw [hword, hvalue]
  all_goals rw [hclear]; rfl

/-- **An exact sum of two dyadics is delivered alike.** -/
theorem agrees_sum {P : IEEEFloat.Policy} (hP : Conforms P (hardwareFormat fmt))
    (h : fmt.isIEEE = true) (hfrac : 2 ≤ fmt.fracWidth) {mode : IEEERoundingMode}
    {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? mode = some rm) {q : ℚ}
    {a b : Numerics.Dyadic} (hreal : (q : ℝ) = a.toReal + b.toReal) {zs : Bool}
    (hzs : q = 0 → zs = mode.zeroSumSign a.negative b.negative) (denormal : Bool)
    {op : IEEERoundingMode → IEEEOutcome fmt}
    (hvalue : ∀ m, (op m).value = KernelPath.roundedSum fmt m a b)
    (hstatus : ∀ m, (op m).status = dyadicRoundingStatus fmt m (addDyadic a b) (op m).value) :
    Agrees P.tininess mode ((P.finite (hardwareFormat fmt) rm q zs).1,
      (P.finite (hardwareFormat fmt) rm q zs).2 ||| { denormal := denormal }) op := by
  rw [← Dyadic.toReal_addDyadic] at hreal
  by_cases hd : (addDyadic a b).significand = 0
  · have hq : q = 0 := by
      rw [(Dyadic.toReal_eq_zero_iff _).mpr hd] at hreal
      exact_mod_cast hreal
    have hv (m : IEEERoundingMode) :
        (op m).value = zeroForExactSum fmt m a.negative b.negative := by
      rw [hvalue, KernelPath.roundedSum, ite_eq_left (by simpa using hd)]
    rw [hq]
    exact agrees_zero P h hd denormal (by rw [hv, hzs hq]; rfl)
      (fun m => by rw [hv]; simp [zeroForExactSum]) hstatus
  · exact agrees_finite hP h hfrac hm hd hreal zs denormal
      (fun m => by rw [hvalue, KernelPath.roundedSum, ite_eq_right (by simpa using hd)]) hstatus

/-- An exact product of two dyadics is delivered alike. -/
theorem agrees_product {P : IEEEFloat.Policy} (hP : Conforms P (hardwareFormat fmt))
    (h : fmt.isIEEE = true) (hfrac : 2 ≤ fmt.fracWidth) {mode : IEEERoundingMode}
    {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? mode = some rm) {q : ℚ}
    {d : Numerics.Dyadic} (hreal : (q : ℝ) = d.toReal) (denormal : Bool)
    {op : IEEERoundingMode → IEEEOutcome fmt}
    (hvalue : ∀ m, (op m).value = Internal.Directed.roundDyadic fmt m d)
    (hstatus : ∀ m, (op m).status = dyadicRoundingStatus fmt m d (op m).value) :
    Agrees P.tininess mode ((P.finite (hardwareFormat fmt) rm q d.negative).1,
      (P.finite (hardwareFormat fmt) rm q d.negative).2 ||| { denormal := denormal }) op := by
  by_cases hd : d.significand = 0
  · have hq : q = 0 := by
      rw [(Dyadic.toReal_eq_zero_iff _).mpr hd] at hreal
      exact_mod_cast hreal
    have hv (m : IEEERoundingMode) : (op m).value = zero fmt d.negative := by
      rw [hvalue, ← Internal.Directed.roundDyadic_zero fmt m d.negative d.exponent, ← hd]
    rw [hq]
    exact agrees_zero P h hd denormal (hv mode) (fun m => by rw [hv]; simp) hstatus
  · exact agrees_finite hP h hfrac hm hd hreal _ denormal
      hvalue hstatus

/-- The sign of an exact zero sum is chosen alike. -/
theorem zeroSumSign_eq {mode : IEEERoundingMode} {rm : IEEEFloat.RoundingMode}
    (hm : hardwareMode? mode = some rm) {a b : Numerics.Dyadic} (hsum : a.toReal + b.toReal = 0) :
    (if decide (a.significand = 0) && decide (b.significand = 0) && a.negative == b.negative
      then a.negative else rm == .down) = mode.zeroSumSign a.negative b.negative := by
  have hpos (d : Numerics.Dyadic) (hd : d.significand ≠ 0) :
      0 < (d.significand : ℝ) * bpow d.exponent :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)) (Flocq.bpow.pos _ _)
  have hzero (d : Numerics.Dyadic) := Dyadic.toReal_eq_zero_iff d
  have hcases : (a.significand = 0 ∧ b.significand = 0) ∨
      (a.significand ≠ 0 ∧ a.negative ≠ b.negative) := by
    by_cases ha : a.significand = 0
    · refine Or.inl ⟨ha, (hzero b).mp ?_⟩
      rwa [(hzero a).mpr ha, zero_add] at hsum
    · have hb : b.significand ≠ 0 := fun hb => ha ((hzero a).mp (by
        rwa [(hzero b).mpr hb, add_zero] at hsum))
      refine Or.inr ⟨ha, fun hs => ?_⟩
      have h1 := hpos a ha
      have h2 := hpos b hb
      rw [toReal_dyadic_eq a, toReal_dyadic_eq b, hs] at hsum
      cases hn : b.negative <;> simp only [hn, Bool.false_eq_true, ite_true, ite_false] at hsum <;>
        linarith
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hs⟩
  · cases mode <;> simp only [hardwareMode?, Option.some.injEq, reduceCtorEq] at hm <;>
      subst hm <;> cases a.negative <;> cases b.negative <;>
      simp [ha, hb, IEEERoundingMode.zeroSumSign]
  · cases mode <;> simp only [hardwareMode?, Option.some.injEq, reduceCtorEq] at hm <;>
      subst hm <;> cases ha' : a.negative <;> cases hb' : b.negative <;>
      simp_all [IEEERoundingMode.zeroSumSign]

/-- lean-hardware-float decodes a finite word to the value, the sign and the zero test of
FloatLib's dyadic. -/
theorem decode_of_toDyadic (h : fmt.isIEEE = true) {x : Model fmt} {d : Numerics.Dyadic}
    (hd : toDyadic? x = some d) :
    ∃ be m, IEEEFloat.decode (toHardware x) = .finite d.negative be m ∧
      ((IEEEFloat.Value.finite d.negative be m : IEEEFloat.Value (hardwareFormat fmt)).rat : ℝ) =
        d.toReal ∧
      (IEEEFloat.Value.finite d.negative be m : IEEEFloat.Value (hardwareFormat fmt)).isZero =
        decide (d.significand = 0) := by
  have hfinite := isFinite_eq_true_of_toDyadic?_some hd
  have hsign := sign_eq_signBit_of_toDyadic?_some hd
  have hdecode : IEEEFloat.decode (toHardware x) =
      .finite d.negative (expField x) (fracField x) := by
    have hexp : expField x ≠ fmt.expAllOnesNat := by
      simpa [isFinite, FloatFormat.encoding_eq_ieee_of_isIEEE fmt h, IEEE.isFinite] using hfinite
    rw [decode_toHardware, ite_eq_right hexp, hsign]
  refine ⟨_, _, hdecode, ?_, ?_⟩
  · have hrat := toReal_eq_toHardware h x
    unfold IEEEFloat.Bits.toRat? at hrat
    rw [hdecode, toReal_eq, hd] at hrat
    exact hrat.symm
  · have hzero := isZero_toHardware h x
    unfold IEEEFloat.Bits.isZero at hzero
    rw [hdecode] at hzero
    rw [hzero, Bool.eq_iff_iff, isZero_eq_true_iff_toReal_eq_zero x hfinite, toReal_eq, hd,
      decide_eq_true_iff]
    exact Dyadic.toReal_eq_zero_iff d

/-- The flag of a subnormal operand is the only one that `denormalFlag` raises. -/
theorem denormalFlag_eq (P : IEEEFloat.Policy) (f : IEEEFloat.Format)
    (ops : List (IEEEFloat.Bits f)) :
    P.denormalFlag f ops =
      { denormal := P.denormalOperand && ops.any IEEEFloat.Bits.isSubnormal } := by
  unfold IEEEFloat.Policy.denormalFlag IEEEFloat.Spec.denormalFlag
  cases P.denormalOperand <;> rfl

/-- A finite word is not a NaN for lean-hardware-float. -/
theorem isNaN_toHardware_of_toDyadic (h : fmt.isIEEE = true) {x : Model fmt}
    {d : Numerics.Dyadic} (hd : toDyadic? x = some d) : (toHardware x).isNaN = false := by
  rw [isNaN_toHardware h]
  exact isNaN_eq_false_of_isFinite_eq_true x (isFinite_eq_true_of_toDyadic?_some hd)

/-- **Addition agrees on finite operands**: the word and the five IEEE flags of `Agrees`. -/
theorem add_agrees_of_isFinite {P : IEEEFloat.Policy} (hP : Conforms P (hardwareFormat fmt))
    (h : fmt.isIEEE = true) (hfrac : 2 ≤ fmt.fracWidth) {mode : IEEERoundingMode}
    {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? mode = some rm) {x y : Model fmt}
    (hx : isFinite x = true) (hy : isFinite y = true) :
    Agrees P.tininess mode
      (IEEEFloat.Spec.add P (hardwareFormat fmt) rm (toHardware x) (toHardware y))
      (fun m => Model.add x y (mode := m) (status := true)) := by
  obtain ⟨dx, hdx⟩ := exists_toDyadic?_of_isFinite hx
  obtain ⟨dy, hdy⟩ := exists_toDyadic?_of_isFinite hy
  obtain ⟨bx, mx, hcx, hrx, hzx⟩ := decode_of_toDyadic h hdx
  obtain ⟨by', my, hcy, hry, hzy⟩ := decode_of_toDyadic h hdy
  have hnan := hP.lawful.nan2_none _ _ (isNaN_toHardware_of_toDyadic h hdx)
    (isNaN_toHardware_of_toDyadic h hdy)
  have hspec : IEEEFloat.Spec.add P (hardwareFormat fmt) rm (toHardware x) (toHardware y) =
      ((P.finite (hardwareFormat fmt) rm
          ((IEEEFloat.Value.finite dx.negative bx mx : IEEEFloat.Value (hardwareFormat fmt)).rat +
            (IEEEFloat.Value.finite dy.negative by' my : IEEEFloat.Value (hardwareFormat fmt)).rat)
          (IEEEFloat.Spec.sumZeroSign (hardwareFormat fmt) rm (.finite dx.negative bx mx)
            (.finite dy.negative by' my))).1,
        (P.finite (hardwareFormat fmt) rm
          ((IEEEFloat.Value.finite dx.negative bx mx : IEEEFloat.Value (hardwareFormat fmt)).rat +
            (IEEEFloat.Value.finite dy.negative by' my : IEEEFloat.Value (hardwareFormat fmt)).rat)
          (IEEEFloat.Spec.sumZeroSign (hardwareFormat fmt) rm (.finite dx.negative bx mx)
            (.finite dy.negative by' my))).2 |||
          P.denormalFlag (hardwareFormat fmt) [toHardware x, toHardware y]) := by
    unfold IEEEFloat.Spec.add IEEEFloat.Policy.unpack2
    simp only [hP.flushInput, hnan, hcx, hcy]
  rw [hspec, denormalFlag_eq]
  have hreal : (((IEEEFloat.Value.finite dx.negative bx mx :
      IEEEFloat.Value (hardwareFormat fmt)).rat + (IEEEFloat.Value.finite dy.negative by' my :
      IEEEFloat.Value (hardwareFormat fmt)).rat : ℚ) : ℝ) = dx.toReal + dy.toReal := by
    rw [← hrx, ← hry]; exact Rat.cast_add _ _
  refine agrees_sum hP h hfrac hm hreal (fun hq => ?_) _
    (fun m => ?_) (fun m => ?_)
  · rw [← zeroSumSign_eq hm (by rw [← hreal, hq, Rat.cast_zero])]
    unfold IEEEFloat.Spec.sumZeroSign
    rw [hzx, hzy]
    rfl
  · rw [add_status_of_toDyadic m hdx hdy]
    exact KernelPath.add_of_finite m x y dx dy hdx hdy
  · rw [add_status_of_toDyadic m hdx hdy]

/-- **Multiplication agrees on finite operands**: the word and the five IEEE flags of `Agrees`. -/
theorem mul_agrees_of_isFinite {P : IEEEFloat.Policy} (hP : Conforms P (hardwareFormat fmt))
    (h : fmt.isIEEE = true) (hfrac : 2 ≤ fmt.fracWidth) {mode : IEEERoundingMode}
    {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? mode = some rm) {x y : Model fmt}
    (hx : isFinite x = true) (hy : isFinite y = true) :
    Agrees P.tininess mode
      (IEEEFloat.Spec.mul P (hardwareFormat fmt) rm (toHardware x) (toHardware y))
      (fun m => Model.mul x y (mode := m) (status := true)) := by
  obtain ⟨dx, hdx⟩ := exists_toDyadic?_of_isFinite hx
  obtain ⟨dy, hdy⟩ := exists_toDyadic?_of_isFinite hy
  obtain ⟨bx, mx, hcx, hrx, -⟩ := decode_of_toDyadic h hdx
  obtain ⟨by', my, hcy, hry, -⟩ := decode_of_toDyadic h hdy
  have hnan := hP.lawful.nan2_none _ _ (isNaN_toHardware_of_toDyadic h hdx)
    (isNaN_toHardware_of_toDyadic h hdy)
  unfold IEEEFloat.Spec.mul IEEEFloat.Policy.unpack2
  simp only [hP.flushInput, hnan, hcx, hcy, denormalFlag_eq, sign_toHardware,
    ← sign_eq_signBit_of_toDyadic?_some hdx, ← sign_eq_signBit_of_toDyadic?_some hdy]
  refine agrees_product hP h hfrac hm (d := ⟨Bool.xor dx.negative dy.negative,
    dx.significand * dy.significand, dx.exponent + dy.exponent⟩) ?_ _ (fun m => ?_) (fun m => ?_)
  · refine (Rat.cast_mul _ _).trans ?_
    rw [hrx, hry]
    exact (Dyadic.toReal_mul dx dy).symm
  · rw [mul_status_of_toDyadic m hdx hdy]
    exact KernelPath.mul_of_finite m x y dx dy hdx hdy
  · rw [mul_status_of_toDyadic m hdx hdy]

/-- **Fused multiply-add agrees on finite operands**: the word and the five IEEE flags of
`Agrees`. -/
theorem fma_agrees_of_isFinite {P : IEEEFloat.Policy} (hP : Conforms P (hardwareFormat fmt))
    (h : fmt.isIEEE = true) (hfrac : 2 ≤ fmt.fracWidth) {mode : IEEERoundingMode}
    {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? mode = some rm) {x y z : Model fmt}
    (hx : isFinite x = true) (hy : isFinite y = true) (hz : isFinite z = true) :
    Agrees P.tininess mode
      (IEEEFloat.Spec.fma P (hardwareFormat fmt) rm (toHardware x) (toHardware y) (toHardware z))
      (fun m => Model.fma x y z (mode := m) (status := true)) := by
  obtain ⟨dx, hdx⟩ := exists_toDyadic?_of_isFinite hx
  obtain ⟨dy, hdy⟩ := exists_toDyadic?_of_isFinite hy
  obtain ⟨dz, hdz⟩ := exists_toDyadic?_of_isFinite hz
  obtain ⟨bx, mx, hcx, hrx, -⟩ := decode_of_toDyadic h hdx
  obtain ⟨by', my, hcy, hry, -⟩ := decode_of_toDyadic h hdy
  obtain ⟨bz, mz, hcz, hrz, hzz⟩ := decode_of_toDyadic h hdz
  have hnan := hP.lawful.nan3_none _ _ _ (isNaN_toHardware_of_toDyadic h hdx)
    (isNaN_toHardware_of_toDyadic h hdy) (isNaN_toHardware_of_toDyadic h hdz)
  have hprod := Dyadic.toReal_mul dx dy
  unfold IEEEFloat.Spec.fma IEEEFloat.Policy.unpack3
  simp only [hP.flushInput, hnan, hcx, hcy, hcz, denormalFlag_eq, IEEEFloat.Value.isInf,
    IEEEFloat.Value.sign, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_eq_true,
    ite_false]
  refine agrees_sum hP h hfrac hm (a := ⟨Bool.xor dx.negative dy.negative,
    dx.significand * dy.significand, dx.exponent + dy.exponent⟩) (b := dz)
    ?_ (fun hq => ?_) _ (fun m => ?_) (fun m => ?_)
  · refine (Rat.cast_add _ _).trans ?_
    rw [hrz, hprod, ← hrx, ← hry]
    exact congrArg (· + _) (Rat.cast_mul _ _)
  · have hcast := congrArg (Rat.cast (K := ℝ)) hq
    have hsplit := (Rat.cast_add (α := ℝ) _ _).symm.trans hcast
    rw [hrz, Rat.cast_zero] at hsplit
    have hmul := (Rat.cast_mul (α := ℝ)
      (IEEEFloat.Value.finite dx.negative bx mx : IEEEFloat.Value (hardwareFormat fmt)).rat
      (IEEEFloat.Value.finite dy.negative by' my : IEEEFloat.Value (hardwareFormat fmt)).rat)
    rw [hrx, hry, ← hprod] at hmul
    rw [← zeroSumSign_eq hm ((congrArg (· + dz.toReal) hmul).symm.trans hsplit), hzz]
    have hp : decide ((IEEEFloat.Value.finite dx.negative bx mx :
        IEEEFloat.Value (hardwareFormat fmt)).rat * (IEEEFloat.Value.finite dy.negative by' my :
        IEEEFloat.Value (hardwareFormat fmt)).rat = 0) =
        decide (dx.significand * dy.significand = 0) := by
      rw [decide_eq_decide]
      refine Iff.trans ?_ (Dyadic.toReal_eq_zero_iff ⟨Bool.xor dx.negative dy.negative,
        dx.significand * dy.significand, dx.exponent + dy.exponent⟩)
      rw [← hmul]
      exact Rat.cast_eq_zero.symm
    rw [hp]
  · rw [fma_status_of_toDyadic m hdx hdy hdz]
    exact KernelPath.fma_of_finite m x y z dx dy dz hdx hdy hdz
  · rw [fma_status_of_toDyadic m hdx hdy hdz]

end FloatLib.HardwareFloat
