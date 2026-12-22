/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLibHardware.Operations

import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Proof
import FloatLib.Floats.Formats.BinaryInterchange.KernelPath.Reference
import FloatLib.Floats.Formats.BinaryInterchange.Operations.FormatOf.Homogeneous
import FloatLib.Floats.Formats.BinaryInterchange.Operations.Classification.Predicates
import FloatLib.Floats.Formats.BinaryInterchange.Status.Proof
import AArch64Float.Theory.Unpack
import IEEEFloat.Theory.BitFields

/-!
# NaN and infinite operands

Addition, subtraction, multiplication and fused multiply-add agree on every word, NaNs and
infinities included.
-/

@[expose] public section

namespace FloatLib.HardwareFloat

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model
open FloatLib.Floats.Formats

variable {fmt : FloatFormat}

/-- A word is a signaling NaN in both libraries or in neither. -/
theorem isSNaN_toHardware (h : fmt.isIEEE = true) (x : Model fmt) :
    (toHardware x).isSNaN = isSignaling x := by
  have hnan := isNaN_toHardware h x
  rw [Bool.eq_iff_iff, IEEEFloat.Bits.isNaN_iff, bexp_toHardware, frac_toHardware] at hnan
  have hquiet : IEEEFloat.Value.quietBit (hardwareFormat fmt) = 2 ^ (fmt.fracWidth - 1) := rfl
  simp only [isNaN, FloatFormat.encoding_eq_ieee_of_isIEEE fmt h] at hnan
  rw [Bool.eq_iff_iff, IEEEFloat.Bits.isSNaN_iff, bexp_toHardware, frac_toHardware, ← and_assoc,
    hnan, hquiet]
  simp only [isSignaling, FloatFormat.encoding_eq_ieee_of_isIEEE fmt h, IEEE.isSignaling,
    Bool.and_eq_true, and_quietBit_eq_zero_iff, Nat.testBit_eq_decide_div_mod_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, Nat.mod_two_ne_one]

/-- Results with one word, or two NaNs, and no flags but the same invalid and division by zero flags
agree. -/
theorem agrees_exact (h : fmt.isIEEE = true) (t : IEEEFloat.Tininess) (mode : IEEERoundingMode)
    {r : IEEEFloat.Bits (hardwareFormat fmt)} {invalid divideByZero denormal : Bool} {v : Model fmt}
    {op : IEEERoundingMode → IEEEOutcome fmt} (hvalue : (op mode).value = v)
    (hstatus : ∀ m, (op m).status = { invalid := invalid, divideByZero := divideByZero })
    (hword : (r.isNaN = true ∧ isNaN v = true) ∨ r = toHardware v) :
    Agrees t mode
      (r, { invalid := invalid, divByZero := divideByZero, denormal := denormal }) op := by
  refine ⟨?_, fun hnan => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hvalue]
    rcases hword with ⟨h1, h2⟩ | rfl
    · exact h1.trans h2.symm
    · exact isNaN_toHardware h v
  · rw [hvalue] at hnan ⊢
    rcases hword with ⟨-, h2⟩ | rfl
    · rw [h2] at hnan; exact absurd hnan (by decide)
    · rfl
  all_goals rw [hstatus]

/-- Results with one word, or two NaNs, and no flag but the same invalid flag agree. -/
theorem agrees_special (h : fmt.isIEEE = true) (t : IEEEFloat.Tininess) (mode : IEEERoundingMode)
    {r : IEEEFloat.Bits (hardwareFormat fmt)} {invalid denormal : Bool} {v : Model fmt}
    {op : IEEERoundingMode → IEEEOutcome fmt} (hvalue : (op mode).value = v)
    (hstatus : ∀ m, (op m).status = if invalid then { invalid := true } else .clear)
    (hword : (r.isNaN = true ∧ isNaN v = true) ∨ r = toHardware v) :
    Agrees t mode (r, { invalid := invalid, denormal := denormal }) op :=
  agrees_exact h t mode (divideByZero := false) hvalue
    (fun m => (hstatus m).trans (by cases invalid <;> rfl)) hword

/-- A NaN among two operands gives two NaNs, with the invalid flag for a signaling operand. -/
theorem agrees_nan2 {P : IEEEFloat.Policy} (hP : Conforms P (hardwareFormat fmt))
    (h : fmt.isIEEE = true) {x y : Model fmt} (hnan : (isNaN x || isNaN y) = true)
    (t : IEEEFloat.Tininess) (mode : IEEERoundingMode)
    {r : IEEEFloat.Bits (hardwareFormat fmt) × IEEEFloat.Flags}
    {op : IEEERoundingMode → IEEEOutcome fmt}
    (hr : ∀ s, P.nan.nan2 (toHardware x) (toHardware y) = some s → r = s)
    (hvalue : isNaN (op mode).value = true)
    (hstatus : ∀ m, (op m).status =
      if isSignaling x || isSignaling y then { invalid := true } else .clear) :
    Agrees t mode r op := by
  obtain ⟨s, hs, hsn⟩ := hP.nan2 (toHardware x) (toHardware y)
    (by rw [isNaN_toHardware h, isNaN_toHardware h]; exact hnan)
  rw [isSNaN_toHardware h, isSNaN_toHardware h] at hs
  rw [hr _ hs]
  exact agrees_special h t mode (denormal := false) rfl hstatus (Or.inl ⟨hsn, hvalue⟩)

/-- The result of an invalid operation in an IEEE format is a NaN. -/
theorem isNaN_invalidResult (h : fmt.isIEEE = true) : isNaN (invalidResult fmt) = true := by
  rw [invalidResult_eq_canonicalNaN_of_isIEEE fmt h]
  exact isNaN_canonicalNaN (FloatFormat.encoding_eq_ieee_of_isIEEE fmt h)

/-- An infinity decodes to the infinity of its sign. -/
theorem decode_of_isInfinite (h : fmt.isIEEE = true) {x : Model fmt} (hx : isInfinite x = true) :
    IEEEFloat.decode (toHardware x) = .inf (signBit x) := by
  simp only [isInfinite, FloatFormat.encoding_eq_ieee_of_isIEEE fmt h, IEEE.isInfinite,
    Bool.and_eq_true, beq_iff_eq] at hx
  rw [decode_toHardware, hx.1, hx.2]
  simp

/-- The outcome of FloatLib's addition with an operand that is not finite. -/
theorem add_outcome_of_nonFinite {x y : Model fmt} (hxy : isFinite x = false ∨ isFinite y = false)
    (m : IEEERoundingMode) :
    (Model.add x y (mode := m) (status := true)).value = Model.Spec.add x y ∧
    (Model.add x y (mode := m) (status := true)).status =
      if isSignaling x || isSignaling y || (!(isNaN x || isNaN y) &&
        (isInfinite x && isInfinite y && signBit x != signBit y)) then { invalid := true }
      else .clear := by
  rw [← KernelPath.add_of_nonFinite m x y hxy, ← Internal.Status.add_eq,
    ← Internal.Directed.add_eq]
  rw [← toDyadic?_isSome_eq_isFinite, ← toDyadic?_isSome_eq_isFinite] at hxy
  unfold Internal.Status.add
  cases hx : toDyadic? x <;> cases hy : toDyadic? y <;> simp [hx, hy] at hxy <;>
    exact ⟨rfl, rfl⟩

/-- FloatLib's sum with an operand that is not finite. -/
theorem specAdd_of_nonFinite {x y : Model fmt} (hxy : isFinite x = false ∨ isFinite y = false) :
    Model.Spec.add x y = match chooseNaN2 x y with
      | some nan => nan
      | none => if isInfinite x then
            if isInfinite y then if signBit x == signBit y then x else invalidResult fmt else x
          else if isInfinite y then y else invalidResult fmt := by
  rw [← toDyadic?_isSome_eq_isFinite, ← toDyadic?_isSome_eq_isFinite] at hxy
  unfold Model.Spec.add
  cases hx : toDyadic? x <;> cases hy : toDyadic? y <;> simp [hx, hy] at hxy <;> rfl

/-- **Addition agrees** on every pair of words: equal words unless both results are NaNs, and equal
flags. -/
theorem add_agrees {P : IEEEFloat.Policy} (hP : Conforms P (hardwareFormat fmt))
    (h : fmt.isIEEE = true) (hfrac : 2 ≤ fmt.fracWidth) {mode : IEEERoundingMode}
    {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? mode = some rm) (x y : Model fmt) :
    Agrees P.tininess mode
      (IEEEFloat.Spec.add P (hardwareFormat fmt) rm (toHardware x) (toHardware y))
      (fun m => Model.add x y (mode := m) (status := true)) := by
  by_cases hfin : isFinite x = true ∧ isFinite y = true
  · exact add_agrees_of_isFinite hP h hfrac hm hfin.1 hfin.2
  have hxy : isFinite x = false ∨ isFinite y = false := by
    cases hx : isFinite x <;> cases hy : isFinite y <;> simp_all
  have hout := add_outcome_of_nonFinite hxy
  have hspecValue := specAdd_of_nonFinite hxy
  have hinvalid : isNaN (invalidResult fmt) = true := isNaN_invalidResult h
  have hdefault := hP.lawful.defaultNaN_isNaN _ (wf_hardwareFormat hfrac)
  by_cases hnan : (isNaN x || isNaN y) = true
  · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp
      ((chooseNaN2_isSome_iff x y).mpr (by simpa using hnan))
    refine agrees_nan2 hP h hnan _ mode (fun r hr => ?_) ?_ fun m => ?_
    · unfold IEEEFloat.Spec.add IEEEFloat.Policy.unpack2
      simp only [hP.flushInput, hr]
    · rw [(hout mode).1, hspecValue, hn]
      exact isNaN_of_chooseNaN2_eq_some hn
    · rw [(hout m).2, hnan]; simp
  · have hnan' : isNaN x = false ∧ isNaN y = false := by simpa using hnan
    have hchoose := (chooseNaN2_eq_none_iff x y).mpr hnan'
    have hsx := isSignaling_eq_false_of_isNaN_eq_false x hnan'.1
    have hsy := isSignaling_eq_false_of_isNaN_eq_false y hnan'.2
    have hnone := hP.lawful.nan2_none (toHardware x) (toHardware y)
      (by rw [isNaN_toHardware h, hnan'.1]) (by rw [isNaN_toHardware h, hnan'.2])
    simp only [hchoose] at hspecValue
    have hstatus (m : IEEERoundingMode) := (hout m).2
    simp only [hsx, hsy, hnan'.1, hnan'.2, Bool.or_false, Bool.not_false, Bool.true_and,
      Bool.false_or] at hstatus
    unfold IEEEFloat.Spec.add IEEEFloat.Policy.unpack2
    simp only [hP.flushInput, hnone]
    cases hix : isInfinite x <;> cases hiy : isInfinite y
    · have hfx := isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false x hnan'.1 hix
      have hfy := isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false y hnan'.2 hiy
      exact absurd ⟨hfx, hfy⟩ hfin
    · have hfx := isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false x hnan'.1 hix
      obtain ⟨dx, hdx⟩ := exists_toDyadic?_of_isFinite hfx
      obtain ⟨bx, mx, hcx, -, -⟩ := decode_of_toDyadic h hdx
      simp only [hcx, decode_of_isInfinite h hiy, denormalFlag_eq]
      simp only [hix, hiy, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]
        at hspecValue hstatus
      refine agrees_special h _ mode (v := y) ((hout mode).1.trans hspecValue) hstatus
        (Or.inr ?_)
      rw [IEEEFloat.Spec.inf, encode_inf h, ← (eq_nativeOverflow_of_isInfinite hiy).2]
    · have hfy := isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false y hnan'.2 hiy
      obtain ⟨dy, hdy⟩ := exists_toDyadic?_of_isFinite hfy
      obtain ⟨by', my, hcy, -, -⟩ := decode_of_toDyadic h hdy
      simp only [hcy, decode_of_isInfinite h hix, denormalFlag_eq]
      simp only [hix, hiy, Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false, ite_true]
        at hspecValue hstatus
      refine agrees_special h _ mode (v := x) ((hout mode).1.trans hspecValue) hstatus
        (Or.inr ?_)
      rw [IEEEFloat.Spec.inf, encode_inf h, ← (eq_nativeOverflow_of_isInfinite hix).2]
    · simp only [decode_of_isInfinite h hix, decode_of_isInfinite h hiy]
      simp only [hix, hiy, Bool.true_and, ite_true] at hspecValue hstatus
      cases hs : signBit x == signBit y
      · have hne : (signBit x != signBit y) = true := by simp [bne, hs]
        simp only [hs, hne, Bool.false_eq_true, ite_false, ite_true] at hspecValue hstatus ⊢
        exact agrees_special h _ mode (invalid := true) (denormal := false)
          ((hout mode).1.trans hspecValue) hstatus
          (Or.inl ⟨hdefault, hinvalid⟩)
      · have hne : (signBit x != signBit y) = false := by simp [bne, hs]
        simp only [hs, hne, Bool.false_eq_true, ite_false, ite_true] at hspecValue hstatus ⊢
        refine agrees_special h _ mode (invalid := false) (denormal := false)
          ((hout mode).1.trans hspecValue) hstatus (Or.inr ?_)
        rw [IEEEFloat.Spec.inf, encode_inf h, ← (eq_nativeOverflow_of_isInfinite hix).2]

/-- Negation flips the sign bit of the word in both libraries. -/
theorem toHardware_neg (h : fmt.isIEEE = true) (x : Model fmt) :
    toHardware (neg x) = IEEEFloat.Spec.neg (hardwareFormat fmt) (toHardware x) := by
  apply IEEEFloat.decode_injective
  rw [IEEEFloat.Spec.decode_neg, decode_toHardware, decode_toHardware]
  simp only [expField_neg, fracField_neg, signBit_neg,
    FloatFormat.supportsSignedZero_eq_true_of_isIEEE fmt h, ite_true]
  split_ifs <;> rfl

/-- Negation keeps a NaN signaling or quiet. -/
theorem isSignaling_neg (h : fmt.isIEEE = true) (x : Model fmt) :
    isSignaling (neg x) = isSignaling x := by
  rw [← isSNaN_toHardware h, toHardware_neg h, IEEEFloat.Spec.isSNaN_neg, isSNaN_toHardware h]

/-- Without a NaN operand, a difference of lean-hardware-float is the sum with the negated
subtrahend. -/
theorem spec_sub_eq_add_neg {P : IEEEFloat.Policy} {f : IEEEFloat.Format} (hP : Conforms P f)
    (rm : IEEEFloat.RoundingMode) {a b : IEEEFloat.Bits f} (ha : a.isNaN = false)
    (hb : b.isNaN = false) :
    IEEEFloat.Spec.sub P f rm a b = IEEEFloat.Spec.add P f rm a (IEEEFloat.Spec.neg f b) := by
  have hrat := IEEEFloat.Spec.rat_neg b
  have hflag (ops : List (IEEEFloat.Bits f)) :
      P.denormalFlag f (ops ++ [IEEEFloat.Spec.neg f b]) = P.denormalFlag f (ops ++ [b]) := by
    simp [denormalFlag_eq, IEEEFloat.Spec.isSubnormal_neg]
  have hflag1 := hflag []
  have hflag2 := hflag [a]
  simp only [List.nil_append, List.cons_append] at hflag1 hflag2
  unfold IEEEFloat.Spec.sub IEEEFloat.Spec.add IEEEFloat.Policy.unpack2
  simp only [hP.flushInput, hP.lawful.nan2_none _ _ ha hb,
    hP.lawful.nan2_none _ _ ha ((IEEEFloat.Spec.isNaN_neg b).trans hb), hflag1, hflag2]
  rw [IEEEFloat.Spec.decode_neg] at hrat ⊢
  unfold IEEEFloat.Bits.isNaN at ha hb
  cases hda : IEEEFloat.decode a <;> cases hdb : IEEEFloat.decode b <;>
    simp only [hda, hdb, IEEEFloat.Value.isNaN, Bool.true_eq_false] at ha hb hrat ⊢
  · rw [hrat, Rat.sub_eq_add_neg]
  · rename_i s t
    cases s <;> cases t <;> rfl

/-- **Subtraction agrees** on every pair of words: equal words unless both results are NaNs, and
equal flags. -/
theorem sub_agrees {P : IEEEFloat.Policy} (hP : Conforms P (hardwareFormat fmt))
    (h : fmt.isIEEE = true) (hfrac : 2 ≤ fmt.fracWidth) {mode : IEEERoundingMode}
    {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? mode = some rm) (x y : Model fmt) :
    Agrees P.tininess mode
      (IEEEFloat.Spec.sub P (hardwareFormat fmt) rm (toHardware x) (toHardware y))
      (fun m => Model.sub x y (mode := m) (status := true)) := by
  have hsub (m : IEEERoundingMode) : Model.sub x y (mode := m) (status := true) =
      Model.add x (neg y) (mode := m) (status := true) := by
    rw [← Internal.Status.sub_eq, ← Internal.Status.add_eq]; rfl
  simp only [hsub]
  by_cases hnan : (isNaN x || isNaN y) = true
  · have hxy : isFinite x = false ∨ isFinite (neg y) = false := by
      rw [isFinite_neg]
      rcases Bool.or_eq_true _ _ ▸ hnan with hx | hy
      · exact Or.inl (isFinite_eq_false_of_isNaN hx)
      · exact Or.inr (isFinite_eq_false_of_isNaN hy)
    refine agrees_nan2 hP h hnan _ mode (fun r hr => ?_) ?_ fun m => ?_
    · unfold IEEEFloat.Spec.sub IEEEFloat.Policy.unpack2
      simp only [hP.flushInput, hr]
    · have hnan' : isNaN x = true ∨ isNaN (neg y) = true := by simpa using hnan
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp ((chooseNaN2_isSome_iff x (neg y)).mpr hnan')
      rw [(add_outcome_of_nonFinite hxy mode).1, specAdd_of_nonFinite hxy, hn]
      exact isNaN_of_chooseNaN2_eq_some hn
    · rw [(add_outcome_of_nonFinite hxy m).2, isNaN_neg, hnan, isSignaling_neg h]; simp
  · have hnan' : isNaN x = false ∧ isNaN y = false := by simpa using hnan
    rw [spec_sub_eq_add_neg hP rm ((isNaN_toHardware h x).trans hnan'.1)
      ((isNaN_toHardware h y).trans hnan'.2), ← toHardware_neg h]
    exact add_agrees hP h hfrac hm x (neg y)

/-- The outcome of FloatLib's multiplication with an operand that is not finite. -/
theorem mul_outcome_of_nonFinite {x y : Model fmt} (hxy : isFinite x = false ∨ isFinite y = false)
    (m : IEEERoundingMode) :
    (Model.mul x y (mode := m) (status := true)).value = Model.Spec.mul x y ∧
    (Model.mul x y (mode := m) (status := true)).status =
      if isSignaling x || isSignaling y || (!(isNaN x || isNaN y) &&
        ((isInfinite x && isZero y) || (isInfinite y && isZero x))) then { invalid := true }
      else .clear := by
  rw [← KernelPath.mul_of_nonFinite m x y hxy, ← Internal.Status.mul_eq,
    ← Internal.Directed.mul_eq]
  rw [← toDyadic?_isSome_eq_isFinite, ← toDyadic?_isSome_eq_isFinite] at hxy
  unfold Internal.Status.mul
  cases hx : toDyadic? x <;> cases hy : toDyadic? y <;> simp [hx, hy] at hxy <;>
    exact ⟨rfl, rfl⟩

/-- **Multiplication agrees** on every pair of words: equal words unless both results are NaNs, and
equal flags. -/
theorem mul_agrees {P : IEEEFloat.Policy} (hP : Conforms P (hardwareFormat fmt))
    (h : fmt.isIEEE = true) (hfrac : 2 ≤ fmt.fracWidth) {mode : IEEERoundingMode}
    {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? mode = some rm) (x y : Model fmt) :
    Agrees P.tininess mode
      (IEEEFloat.Spec.mul P (hardwareFormat fmt) rm (toHardware x) (toHardware y))
      (fun m => Model.mul x y (mode := m) (status := true)) := by
  by_cases hfin : isFinite x = true ∧ isFinite y = true
  · exact mul_agrees_of_isFinite hP h hfrac hm hfin.1 hfin.2
  have hxy : isFinite x = false ∨ isFinite y = false := by
    cases hx : isFinite x <;> cases hy : isFinite y <;> simp_all
  have hout := mul_outcome_of_nonFinite hxy
  have hspecValue : Model.Spec.mul x y = match chooseNaN2 x y with
      | some nan => nan
      | none => if isInfinite x then
            if isZero y then invalidResult fmt else nativeOverflow fmt (signBit x != signBit y)
          else if isInfinite y then
            if isZero x then invalidResult fmt else nativeOverflow fmt (signBit x != signBit y)
          else invalidResult fmt := by
    rw [← toDyadic?_isSome_eq_isFinite, ← toDyadic?_isSome_eq_isFinite] at hxy
    unfold Model.Spec.mul
    cases hx : toDyadic? x <;> cases hy : toDyadic? y <;> simp [hx, hy] at hxy <;> rfl
  have hinvalid : isNaN (invalidResult fmt) = true := isNaN_invalidResult h
  have hdefault := hP.lawful.defaultNaN_isNaN _ (wf_hardwareFormat hfrac)
  by_cases hnan : (isNaN x || isNaN y) = true
  · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp
      ((chooseNaN2_isSome_iff x y).mpr (by simpa using hnan))
    refine agrees_nan2 hP h hnan _ mode (fun r hr => ?_) ?_ fun m => ?_
    · unfold IEEEFloat.Spec.mul IEEEFloat.Policy.unpack2
      simp only [hP.flushInput, hr]
    · rw [(hout mode).1, hspecValue, hn]
      exact isNaN_of_chooseNaN2_eq_some hn
    · rw [(hout m).2, hnan]; simp
  · have hnan' : isNaN x = false ∧ isNaN y = false := by simpa using hnan
    have hchoose := (chooseNaN2_eq_none_iff x y).mpr hnan'
    have hsx := isSignaling_eq_false_of_isNaN_eq_false x hnan'.1
    have hsy := isSignaling_eq_false_of_isNaN_eq_false y hnan'.2
    have hnone := hP.lawful.nan2_none (toHardware x) (toHardware y)
      (by rw [isNaN_toHardware h, hnan'.1]) (by rw [isNaN_toHardware h, hnan'.2])
    simp only [hchoose] at hspecValue
    have hstatus (m : IEEERoundingMode) := (hout m).2
    simp only [hsx, hsy, hnan'.1, hnan'.2, Bool.or_false, Bool.not_false, Bool.true_and,
      Bool.false_or] at hstatus
    have hzx : (IEEEFloat.decode (toHardware x)).isZero = isZero x := isZero_toHardware h x
    have hzy : (IEEEFloat.decode (toHardware y)).isZero = isZero y := isZero_toHardware h y
    have hword := encode_inf h (signBit x != signBit y)
    unfold IEEEFloat.Spec.mul IEEEFloat.Policy.unpack2
    simp only [hP.flushInput, hnone, sign_toHardware]
    cases hix : isInfinite x
    · have hfx := isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false x hnan'.1 hix
      cases hiy : isInfinite y
      · have hfy := isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false y hnan'.2 hiy
        exact absurd ⟨hfx, hfy⟩ hfin
      obtain ⟨dx, hdx⟩ := exists_toDyadic?_of_isFinite hfx
      obtain ⟨bx, mx, hcx, -, -⟩ := decode_of_toDyadic h hdx
      rw [hcx] at hzx
      simp only [hcx, decode_of_isInfinite h hiy, denormalFlag_eq, hzx]
      simp only [hix, hiy, Bool.false_and, Bool.true_and, Bool.false_or, Bool.false_eq_true,
        ite_false, ite_true] at hspecValue hstatus
      cases hz : isZero x <;>
        simp only [hz, Bool.false_eq_true, ite_false, ite_true] at hspecValue hstatus ⊢
      · exact agrees_special h _ mode (invalid := false)
          ((hout mode).1.trans hspecValue) hstatus (Or.inr hword)
      · exact agrees_special h _ mode (invalid := true) (denormal := false)
          ((hout mode).1.trans hspecValue) hstatus
          (Or.inl ⟨hdefault, hinvalid⟩)
    · have hzx' : isZero x = false := by
        rw [← hzx, decode_of_isInfinite h hix]; rfl
      simp only [decode_of_isInfinite h hix, denormalFlag_eq, hzy]
      simp only [hix, hzx', Bool.true_and, Bool.and_false, Bool.or_false, ite_true]
        at hspecValue hstatus
      cases hz : isZero y <;>
        simp only [hz, Bool.false_eq_true, ite_false, ite_true] at hspecValue hstatus ⊢
      · exact agrees_special h _ mode (invalid := false)
          ((hout mode).1.trans hspecValue) hstatus (Or.inr hword)
      · exact agrees_special h _ mode (invalid := true) (denormal := false)
          ((hout mode).1.trans hspecValue) hstatus
          (Or.inl ⟨hdefault, hinvalid⟩)

/-- The outcome of FloatLib's fused multiply-add with an operand that is not finite. -/
theorem fma_outcome_of_nonFinite {x y z : Model fmt}
    (hxyz : isFinite x = false ∨ isFinite y = false ∨ isFinite z = false) (m : IEEERoundingMode) :
    (Model.fma x y z (mode := m) (status := true)).value = Model.Spec.fma x y z ∧
    (Model.fma x y z (mode := m) (status := true)).status =
      if isSignaling x || isSignaling y || isSignaling z ||
        ((isInfinite x || isInfinite y) && (isZero x || isZero y)) ||
        (!(isNaN x || isNaN y || isNaN z) &&
          ((isInfinite x || isInfinite y) && !(isZero x || isZero y) && isInfinite z &&
            signBit z != Bool.xor (signBit x) (signBit y))) then { invalid := true }
      else .clear := by
  rw [← KernelPath.fma_of_nonFinite m x y z hxyz, ← Internal.Status.fma_eq,
    ← Internal.Directed.fma_eq]
  rw [← toDyadic?_isSome_eq_isFinite, ← toDyadic?_isSome_eq_isFinite,
    ← toDyadic?_isSome_eq_isFinite] at hxyz
  unfold Internal.Status.fma
  cases hx : toDyadic? x <;> cases hy : toDyadic? y <;> cases hz : toDyadic? z <;>
    simp [hx, hy, hz] at hxyz <;> exact ⟨rfl, rfl⟩

/-- An infinity is not a zero. -/
theorem isZero_of_isInfinite (h : fmt.isIEEE = true) {x : Model fmt} (hx : isInfinite x = true) :
    isZero x = false := by
  rw [← isZero_toHardware h]
  exact IEEEFloat.Spec.isZero_of_isInf ((isInf_toHardware h x).trans hx)

/-- The two libraries describe the invalid product `0 × ∞` alike. -/
theorem zeroTimesInfinity_eq (h : fmt.isIEEE = true) (x y : Model fmt) :
    ((isInfinite x || isInfinite y) && (isZero x || isZero y)) = zeroTimesInfinity x y := by
  have hx := isZero_of_isInfinite h (x := x)
  have hy := isZero_of_isInfinite h (x := y)
  unfold zeroTimesInfinity
  cases hix : isInfinite x <;> cases hiy : isInfinite y <;> simp_all

/-- The factors of `0 × ∞` are not NaNs. -/
theorem isNaN_of_zeroTimesInfinity (h : fmt.isIEEE = true) {x y : Model fmt}
    (hxy : zeroTimesInfinity x y = true) : isNaN x = false ∧ isNaN y = false := by
  have hzero (w : Model fmt) (hw : isZero w = true) : isNaN w = false :=
    isNaN_eq_false_of_isFinite_eq_true w (isFinite_eq_true_of_isZero_eq_true w hw)
  have hinf (w : Model fmt) (hw : isInfinite w = true) : isNaN w = false := by
    rw [← isNaN_toHardware h]
    unfold IEEEFloat.Bits.isNaN
    rw [decode_of_isInfinite h hw]; rfl
  simp only [zeroTimesInfinity, Bool.or_eq_true, Bool.and_eq_true] at hxy
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨hzero x h1, hinf y h2⟩
  · exact ⟨hinf x h1, hzero y h2⟩

/-- **Fused multiply-add agrees** on every triple of words, in the sense of `FmaAgrees`. -/
theorem fma_agrees {P : IEEEFloat.Policy} (hP : Conforms P (hardwareFormat fmt))
    (h : fmt.isIEEE = true) (hfrac : 2 ≤ fmt.fracWidth) {mode : IEEERoundingMode}
    {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? mode = some rm) (x y z : Model fmt) :
    FmaAgrees P.tininess P.fmaZeroInfQNaN mode
      (IEEEFloat.Spec.fma P (hardwareFormat fmt) rm (toHardware x) (toHardware y) (toHardware z))
      x y z := by
  have hdefault := hP.lawful.defaultNaN_isNaN _ (wf_hardwareFormat hfrac)
  by_cases hfin : isFinite x = true ∧ isFinite y = true ∧ isFinite z = true
  · have hz : isQNaN z = false := by
      rw [isQNaN_eq_nan_and_not_signaling, isNaN_eq_false_of_isFinite_eq_true z hfin.2.2]; rfl
    unfold FmaAgrees
    rw [ite_eq_right (by simp [hz])]
    exact fma_agrees_of_isFinite hP h hfrac hm hfin.1 hfin.2.1 hfin.2.2
  have hxyz : isFinite x = false ∨ isFinite y = false ∨ isFinite z = false := by
    cases hx : isFinite x <;> cases hy : isFinite y <;> cases hz : isFinite z <;> simp_all
  have hvalue (m : IEEERoundingMode) := (fma_outcome_of_nonFinite hxyz m).1
  have hstatus (m : IEEERoundingMode) := (fma_outcome_of_nonFinite hxyz m).2
  have hzero (w : Model fmt) : (IEEEFloat.decode (toHardware w)).isZero = isZero w :=
    isZero_toHardware h w
  have hinf (w : Model fmt) : (IEEEFloat.decode (toHardware w)).isInf = isInfinite w :=
    isInf_toHardware h w
  have hsign (w : Model fmt) : (IEEEFloat.decode (toHardware w)).sign = signBit w := by
    rw [decode_toHardware]; split_ifs <;> rfl
  rw [zeroTimesInfinity_eq h] at hstatus
  have hproduct : ((isZero x && isInfinite y) || (isInfinite x && isZero y)) =
      zeroTimesInfinity x y := rfl
  unfold IEEEFloat.Spec.fma IEEEFloat.Policy.unpack3
  simp only [hP.flushInput, hzero, hinf, hsign, isNaN_toHardware h, hproduct]
  have hquiet : (toHardware z).isQNaN = isQNaN z := by
    rw [AArch64Float.isQNaN_eq, isNaN_toHardware h, isSNaN_toHardware h,
      isQNaN_eq_nan_and_not_signaling]
  by_cases hnan : (isNaN x || isNaN y || isNaN z) = true
  · obtain ⟨r, hr, hrn⟩ := hP.nan3 (toHardware x) (toHardware y) (toHardware z)
      (by simpa only [isNaN_toHardware h] using hnan)
    have hresult : isNaN (Model.fma x y z (mode := mode) (status := true)).value = true := by
      rw [hvalue]
      unfold Model.Spec.fma
      cases hc : chooseNaN3 x y z with
      | some n => exact isNaN_of_chooseNaN3_eq_some hc
      | none =>
          have := (chooseNaN3_eq_none_iff x y z).mp hc
          simp [this] at hnan
    simp only [isSNaN_toHardware h] at hr
    simp only [hr, hquiet]
    simp only [hnan, Bool.not_true, Bool.false_and, Bool.or_false] at hstatus
    unfold FmaAgrees
    cases hproduct : zeroTimesInfinity x y
    · simp only [hproduct, Bool.or_false] at hstatus
      simp only [Bool.and_false, Bool.false_and, Bool.cond_false, Bool.false_eq_true, ite_false]
      exact agrees_special h _ mode (denormal := false) rfl hstatus (Or.inl ⟨hrn, hresult⟩)
    · obtain ⟨hx, hy⟩ := isNaN_of_zeroTimesInfinity h hproduct
      have hsx := isSignaling_eq_false_of_isNaN_eq_false x hx
      have hsy := isSignaling_eq_false_of_isNaN_eq_false y hy
      have hz : isNaN z = true := by simpa [hx, hy] using hnan
      simp only [hproduct, Bool.or_true] at hstatus
      have hinvalid (s : IEEEFloat.Bits (hardwareFormat fmt)) (hs : s.isNaN = true) :
          Agrees P.tininess mode (s, { invalid := true })
            (fun m => Model.fma x y z (mode := m) (status := true)) :=
        agrees_special h _ mode (invalid := true) (denormal := false) rfl hstatus
          (Or.inl ⟨hs, hresult⟩)
      simp only [isQNaN_eq_nan_and_not_signaling, hx, hy, hz, hsx, hsy, Bool.false_or,
        Bool.not_false, Bool.and_true, Bool.true_and]
      cases P.fmaZeroInfQNaN <;> cases isSignaling z
      · exact ⟨rfl, hinvalid r hrn⟩
      · exact hinvalid r hrn
      · exact hinvalid _ hdefault
      · exact hinvalid r hrn
  · have hnan' : (isNaN x = false ∧ isNaN y = false) ∧ isNaN z = false := by simpa using hnan
    have hnone := hP.lawful.nan3_none (toHardware x) (toHardware y) (toHardware z)
      ((isNaN_toHardware h x).trans hnan'.1.1) ((isNaN_toHardware h y).trans hnan'.1.2)
      ((isNaN_toHardware h z).trans hnan'.2)
    have hchoose := (chooseNaN3_eq_none_iff x y z).mpr ⟨hnan'.1.1, hnan'.1.2, hnan'.2⟩
    have hz : isQNaN z = false := by
      rw [isQNaN_eq_nan_and_not_signaling, hnan'.2]; rfl
    have hinvalid : isNaN (invalidResult fmt) = true := isNaN_invalidResult h
    have hinfinity (s : Bool) := encode_inf h s
    unfold Model.Spec.fma at hvalue
    simp only [hchoose] at hvalue
    simp only [isSignaling_eq_false_of_isNaN_eq_false _ hnan'.1.1,
      isSignaling_eq_false_of_isNaN_eq_false _ hnan'.1.2,
      isSignaling_eq_false_of_isNaN_eq_false _ hnan'.2, hnan'.1.1, hnan'.1.2, hnan'.2,
      Bool.or_false, Bool.false_or, Bool.not_false, Bool.true_and] at hstatus
    unfold FmaAgrees
    simp only [hnone, hz, Bool.and_false, Bool.false_eq_true, ite_false, denormalFlag_eq]
    have hxor (a b : Bool) : Bool.xor a b = (a != b) := by cases a <;> cases b <;> rfl
    simp only [hxor] at hvalue hstatus
    cases hi : (isInfinite x || isInfinite y)
    · have hzt : zeroTimesInfinity x y = false := by rw [← zeroTimesInfinity_eq h, hi]; rfl
      have hzi : isInfinite z = true := by
        by_contra hzi
        have hi' : isInfinite x = false ∧ isInfinite y = false := by simpa using hi
        have hfinite (w : Model fmt) :=
          isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false w
        exact hfin ⟨hfinite x hnan'.1.1 hi'.1, hfinite y hnan'.1.2 hi'.2,
          hfinite z hnan'.2 (Bool.eq_false_of_not_eq_true hzi)⟩
      simp only [hi, hzt, hzi, Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false,
        ite_true] at hvalue hstatus ⊢
      refine agrees_special h _ mode (invalid := false) (hvalue mode) hstatus (Or.inr ?_)
      rw [IEEEFloat.Spec.inf, hinfinity, ← (eq_nativeOverflow_of_isInfinite hzi).2]
    · cases hzt : zeroTimesInfinity x y
      · have hzz : (isZero x || isZero y) = false := by
          rw [← zeroTimesInfinity_eq h, hi] at hzt; simpa using hzt
        simp only [hi, hzt, hzz, Bool.not_false, Bool.true_and, Bool.false_or, Bool.false_eq_true,
          ite_false, ite_true] at hvalue hstatus ⊢
        cases hzi : isInfinite z <;> cases hs : signBit z != (signBit x != signBit y) <;>
          simp only [hzi, hs, Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false,
            ite_true] at hvalue hstatus ⊢
        all_goals first
          | exact agrees_special h _ mode (invalid := false) (hvalue mode) hstatus
              (Or.inr (hinfinity _))
          | exact agrees_special h _ mode (invalid := true) (denormal := false) (hvalue mode)
              hstatus (Or.inl ⟨hdefault, hinvalid⟩)
      · have hzz : (isZero x || isZero y) = true := by
          rw [← zeroTimesInfinity_eq h, hi] at hzt; simpa using hzt
        simp only [hi, hzt, hzz, Bool.true_or, ite_true] at hvalue hstatus ⊢
        exact agrees_special h _ mode (invalid := true) (denormal := false) (hvalue mode) hstatus
          (Or.inl ⟨hdefault, hinvalid⟩)

end FloatLib.HardwareFloat
