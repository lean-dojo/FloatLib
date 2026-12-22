/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLibHardware.Policies
public import FloatLibHardware.RationalRounding
public import FloatLibHardware.Tininess
public import FloatLibHardware.Word
public import IEEEFloat.Spec.Generic
public import IEEEFloat.Theory.Tininess

import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.Rounding.DirectedRange
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.DyadicOrder
import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Logarithm
import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.RoundingSemantics.RoundedReal
import FloatLib.Floats.Formats.BinaryInterchange.KernelPath.RationalStatus
import FloatLib.Floats.Formats.BinaryInterchange.KernelPath.Reference
import FloatLib.Floats.Formats.BinaryInterchange.Status.Tininess

/-!
# The words and the flags of a rounded result agree

Both libraries compute an operation on finite operands as one rounding of its exact result, a
nonzero real `x`. `Delivers` states this for FloatLib and `HardwareDelivers` for
lean-hardware-float, and `HardwareDelivers.agrees` says that then the words are equal and so are
all the flags, underflow under the tininess rule of the policy.
-/

@[expose] public section

namespace FloatLib.HardwareFloat

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model
open FloatLib.Floats.Formats

variable {fmt : FloatFormat}

/-- Clearing the sign of a dyadic gives its magnitude. -/
theorem toReal_clear_sign (d : Numerics.Dyadic) :
    ({ d with negative := false } : Numerics.Dyadic).toReal = |d.toReal| := by
  have hnonneg : 0 ≤ (d.significand : ℝ) * bpow d.exponent :=
    mul_nonneg (Nat.cast_nonneg _) (Flocq.bpow.pos _ _).le
  rw [toReal_dyadic_eq, toReal_dyadic_eq]
  cases d.negative <;> simp [abs_of_nonneg hnonneg]

/-- A nonzero dyadic is its magnitude with its sign. -/
theorem signed_abs_toReal (d : Numerics.Dyadic) :
    (if d.negative then -|d.toReal| else |d.toReal|) = d.toReal := by
  have hnonneg : 0 ≤ (d.significand : ℝ) * bpow d.exponent :=
    mul_nonneg (Nat.cast_nonneg _) (Flocq.bpow.pos _ _).le
  rw [toReal_dyadic_eq]
  cases d.negative <;> simp [abs_of_nonneg hnonneg]

/-- A nonzero dyadic is negative exactly when its sign is set. -/
theorem decide_toReal_neg {d : Numerics.Dyadic} (hd : d.significand ≠ 0) :
    decide (d.toReal < 0) = d.negative := by
  have hpos : 0 < (d.significand : ℝ) * bpow d.exponent :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)) (Flocq.bpow.pos _ _)
  rw [toReal_dyadic_eq]
  cases d.negative <;> simp [hpos, hpos.le]

/-- FloatLib's overflow test on an exact dyadic compares its grid rounding with the range. -/
theorem dyadicRoundingOverflows_iff (mode : IEEERoundingMode) {d : Numerics.Dyadic}
    (hd : d.significand ≠ 0) :
    dyadicRoundingOverflows fmt mode d = true ↔
      toReal (posMaxFinite fmt) < |roundAt fmt d.toReal mode| := by
  have hpos : 0 < |d.toReal| := abs_pos.mpr (mt (Dyadic.toReal_eq_zero_iff d).mp hd)
  have h := AlgebraicRounding.posMaxFinite_lt_abs_roundAt_iff (fmt := fmt) mode d.negative hpos
  rw [signed_abs_toReal] at h
  rw [h]
  have hgt (b : Numerics.Dyadic) := cmpDyadic_gt_iff { d with negative := false } b
  have hlt (b : Numerics.Dyadic) := cmpDyadic_lt_iff { d with negative := false } b
  have heq (b : Numerics.Dyadic) := cmpDyadic_eq_iff { d with negative := false } b
  simp only [toReal_clear_sign] at hgt hlt heq
  have hmax := Dyadic.toReal_maxFiniteDyadic fmt
  cases mode <;> cases hs : d.negative <;>
    simp only [dyadicRoundingOverflows, hs, dyadicTruncationOverflows, dyadicMagnitudeOverflows,
      dyadicNearestAwayOverflows, IEEERoundingMode.magnitudeRounding,
      AlgebraicRounding.Overflows, bne_iff_ne, ne_eq, hlt, not_lt, beq_iff_eq, hgt, hmax,
      Bool.false_eq_true, ite_true, ite_false]
  all_goals
    unfold dyadicNearestEvenOverflows
    rw [← hgt, ← heq]
    cases cmpDyadic { d with negative := false } (overflowMidpoint fmt) <;>
      simp [maxFiniteMantissaOdd]

/-- A finite word with a zero exponent field is below the least normal number. -/
theorem abs_toReal_lt_of_isTiny {v : Model fmt} (hv : isTinyAfterRounding v = true) :
    |toReal v| < (minNormalDyadic fmt).toReal := by
  obtain ⟨hfinite, hexp⟩ := (isTinyAfterRounding_eq_true_iff v).mp hv
  obtain ⟨d, hd, -, hsig, hexponent⟩ := KernelPath.toDyadic?_of_isFinite v hfinite
  have hreal : toReal v = d.toReal := by simp [toReal_eq, hd]
  have hmin : (minNormalDyadic fmt).toReal =
      ((2 ^ fmt.fracWidth : ℕ) : ℝ) * bpow fmt.minSubnormalExponent := by
    rw [toReal_dyadic_eq]; simp [minNormalDyadic, pow2_eq_two_pow]
  rw [hreal, ← toReal_clear_sign, toReal_dyadic_eq, hmin]
  by_cases hzero : d.significand = 0
  · simpa [hzero] using Flocq.bpow.pos Numerics.binaryRadix fmt.minSubnormalExponent
  · have he : d.exponent = fmt.minSubnormalExponent := by rw [hexponent hzero, hexp]; simp
    have hs : d.significand < 2 ^ fmt.fracWidth := by
      rw [hsig, hexp]; simpa using fracField_lt_pow2 v
    simp only [Bool.false_eq_true, ite_false, he]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hs) (Flocq.bpow.pos _ _)

/-- FloatLib's tininess test on a delivered rounding is `TinyAfterRounding` of the exact value. -/
theorem dyadicIsTiny_iff {mode : IEEERoundingMode} {d : Numerics.Dyadic} (hd : d.significand ≠ 0)
    {v : Model fmt} (hvalue : toReal v = roundAt fmt d.toReal mode) :
    dyadicIsTinyAfterRounding fmt mode d v = true ↔
      AlgebraicRounding.TinyAfterRounding fmt (mode.magnitudeRounding d.negative) |d.toReal| := by
  have hpos : 0 < |d.toReal| := abs_pos.mpr (mt (Dyadic.toReal_eq_zero_iff d).mp hd)
  have hsub : isTinyAfterRounding v = true → AlgebraicRounding.TinyAfterRounding fmt
      (mode.magnitudeRounding d.negative) |d.toReal| := fun hv => by
    have hlt := abs_toReal_lt_of_isTiny hv
    have h := AlgebraicRounding.abs_roundAt_lt_minNormal_iff (fmt := fmt) mode d.negative hpos
    rw [signed_abs_toReal, ← hvalue] at h
    exact AlgebraicRounding.TinyAfterRounding.of_roundsBelowNormal (h.mp hlt)
  rw [dyadicIsTinyAfterRounding_eq_true_iff, toReal_clear_sign]
  cases hv : isTinyAfterRounding v
  · cases mode <;> cases d.negative <;>
      simp [AlgebraicRounding.TinyAfterRounding, IEEERoundingMode.magnitudeRounding,
        IEEERoundingMode.roundsAwayFromZero]
  · simpa using hsub hv

/-- The flags FloatLib raises for a nonzero exact dyadic. -/
theorem dyadicRoundingStatus_iff (h : fmt.isIEEE = true) (mode : IEEERoundingMode)
    {d : Numerics.Dyadic} (hd : d.significand ≠ 0) :
    let s := dyadicRoundingStatus fmt mode d (Internal.Directed.roundDyadic fmt mode d)
    s.invalid = false ∧ s.divideByZero = false ∧
    (s.overflow = true ↔ toReal (posMaxFinite fmt) < |roundAt fmt d.toReal mode|) ∧
    (s.inexact = true ↔ toReal (posMaxFinite fmt) < |roundAt fmt d.toReal mode| ∨
      roundAt fmt d.toReal mode ≠ d.toReal) ∧
    (s.underflow = true ↔ ¬ toReal (posMaxFinite fmt) < |roundAt fmt d.toReal mode| ∧
      roundAt fmt d.toReal mode ≠ d.toReal ∧
      AlgebraicRounding.TinyAfterRounding fmt (mode.magnitudeRounding d.negative)
        |d.toReal|) := by
  have hover := dyadicRoundingOverflows_iff (fmt := fmt) mode hd
  dsimp only
  unfold dyadicRoundingStatus
  by_cases hbeyond : toReal (posMaxFinite fmt) < |roundAt fmt d.toReal mode|
  · rw [ite_eq_left (hover.mpr hbeyond)]
    simp [hbeyond]
  · obtain ⟨hfinite, hvalue⟩ := (roundDyadic_roundsTo_of_isIEEE h mode d hd).finite
      (not_lt.mp hbeyond)
    have htiny := dyadicIsTiny_iff hd hvalue
    rw [ite_eq_right (mt hover.mp hbeyond), dite_eq_left hfinite]
    have hcmp : (cmpDyadic d (finiteDyadic _ hfinite) != .eq) = true ↔
        roundAt fmt d.toReal mode ≠ d.toReal := by
      obtain ⟨e, he⟩ := exists_toDyadic?_of_isFinite hfinite
      have hreal : toReal (Internal.Directed.roundDyadic fmt mode d) = e.toReal := by
        simp [toReal_eq, he]
      rw [bne_iff_ne, ne_eq, cmpDyadic_eq_iff, finiteDyadic_eq_of_toDyadic hfinite he, ← hvalue,
        hreal, ne_eq, eq_comm]
    simp only [hbeyond, Bool.and_eq_true, htiny, hcmp, false_or, not_false_eq_true, true_and,
      Bool.false_eq_true, and_comm]

/-- Rounding changes a rational in one library exactly when it does in the other. -/
theorem roundAt_ne_iff_rmag (h : fmt.isIEEE = true) {mode : IEEERoundingMode}
    {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? mode = some rm) {q : ℚ} (hq : q ≠ 0) :
    roundAt fmt (q : ℝ) mode ≠ q ↔
      IEEEFloat.Grid.rmag (hardwareFormat fmt) rm (decide (q < 0)) q.abs ≠ q.abs := by
  have hround := signRat_mul_rmag_eq_roundAt h hm hq
  have hq' : q = IEEEFloat.Value.signRat (decide (q < 0)) * q.abs := by
    unfold Rat.abs IEEEFloat.Value.signRat
    by_cases hneg : q < 0
    · simp [hneg, not_le.mpr hneg]
    · simp [hneg, not_lt.mp hneg]
  have hs : IEEEFloat.Value.signRat (decide (q < 0)) ≠ 0 := by
    cases decide (q < 0) <;> simp [IEEEFloat.Value.signRat]
  rw [← hround, ne_eq, ne_eq, Rat.cast_inj, not_iff_not]
  conv_lhs => rhs; rw [hq']
  exact mul_right_inj' hs

/-- The word and the flags lean-hardware-float gives for a nonzero exact rational, without flushing
to zero and without trapped underflow. -/
theorem finite_iff (P : IEEEFloat.Policy) (hflush : P.flushOutput (hardwareFormat fmt) = none)
    (htrap : P.exactTinyUnderflow = false) (h : fmt.isIEEE = true) (hfrac : 2 ≤ fmt.fracWidth)
    {mode : IEEERoundingMode} {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? mode = some rm)
    {q : ℚ} (hq : q ≠ 0) (zs : Bool) :
    let r := P.finite (hardwareFormat fmt) rm q zs
    r.1 = IEEEFloat.encode (IEEEFloat.round (hardwareFormat fmt) rm q).1 ∧
    r.2.invalid = false ∧ r.2.divByZero = false ∧
    (r.2.overflow = true ↔ toReal (posMaxFinite fmt) < |roundAt fmt (q : ℝ) mode|) ∧
    (r.2.precision = true ↔ toReal (posMaxFinite fmt) < |roundAt fmt (q : ℝ) mode| ∨
      roundAt fmt (q : ℝ) mode ≠ q) ∧
    (r.2.underflow = true ↔ ¬ toReal (posMaxFinite fmt) < |roundAt fmt (q : ℝ) mode| ∧
      roundAt fmt (q : ℝ) mode ≠ q ∧
      AlgebraicRounding.TinyAfterRounding fmt
        ((underflowMode P.tininess mode).magnitudeRounding (decide (q < 0))) |(q : ℝ)|) := by
  have hcases := IEEEFloat.Grid.round_cases (wf_hardwareFormat hfrac) rm hq
  have habs := abs_roundAt_eq_rmag h hm hq
  have htiny : IEEEFloat.isTinyWith P.tininess (hardwareFormat fmt) rm q = true ↔
      AlgebraicRounding.TinyAfterRounding fmt
        ((underflowMode P.tininess mode).magnitudeRounding (decide (q < 0))) |(q : ℝ)| := by
    cases P.tininess
    · have hlt : (if q < 0 then -q else q) = |q| := by
        split_ifs with hneg
        · exact (abs_of_neg hneg).symm
        · exact (abs_of_nonneg (not_lt.mp hneg)).symm
      simp only [IEEEFloat.isTinyWith, IEEEFloat.isTinyBefore, underflowMode,
        IEEERoundingMode.magnitudeRounding, AlgebraicRounding.TinyAfterRounding, hlt,
        decide_eq_true_eq, toReal_minNormalDyadic_eq h, ← Rat.cast_abs]
      rw [← Rat.cast_lt (K := ℝ)]
      exact iff_of_eq (congrArg _ ((Rat.cast_zpow (α := ℝ) 2 _).trans (by norm_num)))
    · exact isTiny_iff_tinyAfterRounding h hm hq
  have hexact := roundAt_ne_iff_rmag h hm hq
  have hmaxcast := maxFiniteRat_hardwareFormat h
  have hbeyond : toReal (posMaxFinite fmt) < |roundAt fmt (q : ℝ) mode| ↔
      (hardwareFormat fmt).maxFiniteRat <
        IEEEFloat.Grid.rmag (hardwareFormat fmt) rm (decide (q < 0)) q.abs := by
    rw [habs, ← hmaxcast]; exact Rat.cast_lt
  dsimp only
  simp only [IEEEFloat.Policy.finite, hq, ite_false, IEEEFloat.Policy.roundBits,
    IEEEFloat.Policy.round, hflush, htrap, Bool.false_and, Bool.cond_false, IEEEFloat.roundWith_eq,
    true_and, hbeyond, hexact, ← htiny]
  by_cases hover : (hardwareFormat fmt).maxFiniteRat <
      IEEEFloat.Grid.rmag (hardwareFormat fmt) rm (decide (q < 0)) q.abs
  · rw [hcases.1 hover]
    simp [hover]
  · obtain ⟨be, m, -, -, -, hprec, hov, -, hinv, -, hdiv⟩ := hcases.2 (Rat.not_lt.mp hover)
    rw [hprec, hov, hinv, hdiv]
    simp [hover]

/-! ## Delivering a nonzero real number

`Delivers` and `HardwareDelivers` say what one correct rounding of a nonzero real is in each
library. Both libraries' dyadic, rational and square-root results are instances, and
`HardwareDelivers.agrees` compares them once. -/

/-- FloatLib's operation `op` rounds the nonzero real `x` once in every mode, and its flags describe
that rounding. -/
structure Delivers (x : ℝ) (op : IEEERoundingMode → IEEEOutcome fmt) : Prop where
  /-- The value is the rounding of `x`, or the overflow result of the mode. -/
  value (m : IEEERoundingMode) : RoundsTo fmt m x (decide (x < 0)) (op m).value
  /-- The operation is not invalid. -/
  invalid (m : IEEERoundingMode) : (op m).status.invalid = false
  /-- The operation is not a division by zero. -/
  divideByZero (m : IEEERoundingMode) : (op m).status.divideByZero = false
  /-- Overflow means that the rounding is out of range. -/
  overflow (m : IEEERoundingMode) :
    (op m).status.overflow = true ↔ toReal (posMaxFinite fmt) < |roundAt fmt x m|
  /-- Inexact means that the rounding is out of range or differs from `x`. -/
  inexact (m : IEEERoundingMode) : (op m).status.inexact = true ↔
    toReal (posMaxFinite fmt) < |roundAt fmt x m| ∨ roundAt fmt x m ≠ x
  /-- Underflow means that the rounding is in range, differs from `x` and is tiny. -/
  underflow (m : IEEERoundingMode) : (op m).status.underflow = true ↔
    ¬ toReal (posMaxFinite fmt) < |roundAt fmt x m| ∧ roundAt fmt x m ≠ x ∧
      AlgebraicRounding.TinyAfterRounding fmt (m.magnitudeRounding (decide (x < 0))) |x|

/-- The result `r` of lean-hardware-float is one rounding of the nonzero real `x` in mode `mode`,
with flags that describe it under the tininess rule `t`. -/
structure HardwareDelivers (t : IEEEFloat.Tininess) (mode : IEEERoundingMode) (x : ℝ)
    (r : IEEEFloat.Bits (hardwareFormat fmt) × IEEEFloat.Flags) : Prop where
  /-- The word is that of any FloatLib value that rounds `x`. -/
  word (v : Model fmt) : RoundsTo fmt mode x (decide (x < 0)) v → r.1 = toHardware v
  /-- The operation is not invalid. -/
  invalid : r.2.invalid = false
  /-- The operation is not a division by zero. -/
  divideByZero : r.2.divByZero = false
  /-- Overflow means that the rounding is out of range. -/
  overflow : r.2.overflow = true ↔ toReal (posMaxFinite fmt) < |roundAt fmt x mode|
  /-- The precision flag means that the rounding is out of range or differs from `x`. -/
  inexact : r.2.precision = true ↔
    toReal (posMaxFinite fmt) < |roundAt fmt x mode| ∨ roundAt fmt x mode ≠ x
  /-- Underflow means that the rounding is in range, differs from `x` and is tiny under `t`. -/
  underflow : r.2.underflow = true ↔
    ¬ toReal (posMaxFinite fmt) < |roundAt fmt x mode| ∧ roundAt fmt x mode ≠ x ∧
      AlgebraicRounding.TinyAfterRounding fmt
        ((underflowMode t mode).magnitudeRounding (decide (x < 0))) |x|

/-- Below the least normal number no mode overflows, and all modes agree on exactness. -/
theorem inRange_and_ne_congr (h : fmt.isIEEE = true) (mode mode' : IEEERoundingMode) {x : ℝ}
    (hsmall : |x| < (minNormalDyadic fmt).toReal) :
    (¬ toReal (posMaxFinite fmt) < |roundAt fmt x mode| ∧ roundAt fmt x mode ≠ x) ↔
      (¬ toReal (posMaxFinite fmt) < |roundAt fmt x mode'| ∧ roundAt fmt x mode' ≠ x) := by
  have hmax : |x| ≤ toReal (posMaxFinite fmt) := by
    refine hsmall.le.trans ?_
    have hbound := bpow_minNormal_le_posMaxFinite fmt
    have heq : (minNormalDyadic fmt).toReal = bpow fmt.minNormalExponent := by
      have hmin := minQuantumExp_hardwareFormat h
      rw [toReal_minNormalDyadic_eq h, bpow, Flocq.bpow_binaryRadix]
      congr 1
      rw [fracBits_hardwareFormat] at hmin
      simp only [FloatFormat.minSubnormalExponent, Int.ofNat_eq_natCast] at hmin
      omega
    exact heq ▸ hbound
  have hrange (m : IEEERoundingMode) : ¬ toReal (posMaxFinite fmt) < |roundAt fmt x m| :=
    not_lt.mpr (abs_roundAt_le_posMaxFinite hmax m)
  have hexact (m : IEEERoundingMode) : roundAt fmt x m = x ↔
      Flocq.GenericRepresentable Numerics.binaryRadix (fexpOf fmt) x :=
    ⟨fun heq => heq ▸ genericFormat_roundAt fmt x m, fun hx => roundAt_of_genericFormat fmt hx m⟩
  simp only [hrange, not_false_eq_true, true_and, ne_eq, hexact]

/-- **One rounding of a nonzero real is delivered alike**, word and flags, under either tininess
rule. `denormal` is a further flag that only reports a subnormal operand. -/
theorem HardwareDelivers.agrees (h : fmt.isIEEE = true) {t : IEEEFloat.Tininess}
    {mode : IEEERoundingMode} {x : ℝ} {r : IEEEFloat.Bits (hardwareFormat fmt) × IEEEFloat.Flags}
    (hr : HardwareDelivers t mode x r) {op : IEEERoundingMode → IEEEOutcome fmt}
    (hop : Delivers x op) (denormal : Bool) :
    Agrees t mode (r.1, r.2 ||| { denormal := denormal }) op := by
  have hword := hr.word _ (hop.value mode)
  refine ⟨?_, fun _ => hword, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hword, isNaN_toHardware h]
  · rw [hop.invalid]; exact (Bool.or_false _).trans hr.invalid
  · rw [hop.divideByZero]; exact (Bool.or_false _).trans hr.divideByZero
  · exact (Bool.or_false _).trans (Bool.eq_iff_iff.mpr (hr.overflow.trans (hop.overflow _).symm))
  · refine (Bool.or_false _).trans (Bool.eq_iff_iff.mpr ?_)
    rw [hr.underflow, hop.underflow]
    cases t
    · simp only [underflowMode, ← and_assoc]
      exact and_congr_left fun htiny => inRange_and_ne_congr h _ _ htiny.lt_minNormal
    · rfl
  · exact (Bool.or_false _).trans (Bool.eq_iff_iff.mpr (hr.inexact.trans (hop.inexact _).symm))

/-- lean-hardware-float rounds a nonzero rational once, without flushing to zero and without
trapped underflow. -/
theorem finite_delivers (P : IEEEFloat.Policy) (hflush : P.flushOutput (hardwareFormat fmt) = none)
    (htrap : P.exactTinyUnderflow = false) (h : fmt.isIEEE = true) (hfrac : 2 ≤ fmt.fracWidth)
    {mode : IEEERoundingMode} {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? mode = some rm)
    {q : ℚ} (hq : q ≠ 0) (zs : Bool) :
    HardwareDelivers P.tininess mode (q : ℝ) (P.finite (hardwareFormat fmt) rm q zs) := by
  have hsign : decide ((q : ℝ) < 0) = decide (q < 0) := by simp
  obtain ⟨hword, hinv, hdiv, hover, hprec, hunder⟩ := finite_iff P hflush htrap h hfrac hm hq zs
  exact ⟨fun v hv => hword.trans (encode_round_eq_of_roundsTo h hfrac hm hq (hsign ▸ hv)), hinv,
    hdiv, hover, hprec, by rw [hsign]; exact hunder⟩

/-- FloatLib rounds a nonzero dyadic once. -/
theorem delivers_dyadic (h : fmt.isIEEE = true) {d : Numerics.Dyadic} (hd : d.significand ≠ 0)
    {op : IEEERoundingMode → IEEEOutcome fmt}
    (hvalue : ∀ m, (op m).value = Internal.Directed.roundDyadic fmt m d)
    (hstatus : ∀ m, (op m).status = dyadicRoundingStatus fmt m d (op m).value) :
    Delivers d.toReal op := by
  have hneg := decide_toReal_neg hd
  have hs (m : IEEERoundingMode) := dyadicRoundingStatus_iff h m hd
  simp only [hvalue] at hstatus
  refine ⟨fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_⟩
  · rw [hneg, hvalue]; exact roundDyadic_roundsTo_of_isIEEE h m d hd
  all_goals rw [hstatus]
  · exact (hs m).1
  · exact (hs m).2.1
  · exact (hs m).2.2.1
  · exact (hs m).2.2.2.1
  · rw [hneg]; exact (hs m).2.2.2.2

/-- A nonzero exact dyadic result is delivered alike. -/
theorem agrees_finite {P : IEEEFloat.Policy} (hP : Conforms P (hardwareFormat fmt))
    (h : fmt.isIEEE = true) (hfrac : 2 ≤ fmt.fracWidth)
    {mode : IEEERoundingMode} {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? mode = some rm)
    {q : ℚ} {d : Numerics.Dyadic} (hd : d.significand ≠ 0) (hreal : (q : ℝ) = d.toReal)
    (zs denormal : Bool) {op : IEEERoundingMode → IEEEOutcome fmt}
    (hvalue : ∀ m, (op m).value = Internal.Directed.roundDyadic fmt m d)
    (hstatus : ∀ m, (op m).status = dyadicRoundingStatus fmt m d (op m).value) :
    Agrees P.tininess mode ((P.finite (hardwareFormat fmt) rm q zs).1,
      (P.finite (hardwareFormat fmt) rm q zs).2 ||| { denormal := denormal }) op := by
  have hq : q ≠ 0 := by
    rintro rfl
    exact hd ((Dyadic.toReal_eq_zero_iff d).mp (by rw [← hreal]; simp))
  exact (hreal ▸ finite_delivers P hP.flushOutput hP.exactTinyUnderflow h hfrac hm hq zs).agrees h
    (delivers_dyadic h hd hvalue hstatus) denormal

/-- FloatLib's overflow test on an exact rational compares its grid rounding with the range. -/
theorem rationalRoundingOverflowsScaled_iff (mode : IEEERoundingMode) (sign : Bool) {n d : ℕ}
    (e : ℤ) (hn : n ≠ 0) (hd : d ≠ 0) :
    rationalRoundingOverflowsScaled fmt mode sign n d e = true ↔
      toReal (posMaxFinite fmt) < |roundAt fmt (signedScaledRatToReal sign n d e) mode| := by
  have hpos := scaledRatToReal_pos n d e hn hd
  have h := AlgebraicRounding.posMaxFinite_lt_abs_roundAt_iff (fmt := fmt) mode sign hpos
  refine Iff.trans ?_ h.symm
  have hcompare (b : Numerics.Dyadic) := compareDyadicScaled?_false_eq_compare n d e b hd
  have hmax := Dyadic.toReal_maxFiniteDyadic fmt
  have hge (a b : ℝ) : (compare a b).isGE = true ↔ b ≤ a := by
    rcases lt_trichotomy a b with hlt | heq | hgt
    · simp [compare_lt_iff_lt.mpr hlt, hlt]
    · simp [heq]
    · simp [compare_gt_iff_gt.mpr hgt, hgt.le]
  cases mode <;> cases sign <;>
    simp only [rationalRoundingOverflowsScaled, rationalNearestAwayOverflowsScaled,
      rationalTruncationOverflowsScaled,
      KernelPath.rationalMagnitudeOverflowsScaled_eq fmt n d e hd,
      IEEERoundingMode.magnitudeRounding, AlgebraicRounding.Overflows, hcompare, hmax,
      Option.any_some, hge, Bool.false_eq_true, ite_true, ite_false, beq_iff_eq,
      Option.some.injEq, compare_gt_iff_gt]
  all_goals
    unfold rationalNearestEvenOverflowsScaled
    rw [hcompare]
    rcases lt_trichotomy (scaledRatToReal n d e) (overflowMidpoint fmt).toReal with hlt | heq | hgt
    · simp [compare_lt_iff_lt.mpr hlt, hlt.not_gt, hlt.ne]
    · simp [heq, maxFiniteMantissaOdd]
    · simp [compare_gt_iff_gt.mpr hgt, hgt]

/-- FloatLib's tininess test on a delivered rounding of a rational is `TinyAfterRounding`. -/
theorem rationalIsTiny_iff {mode : IEEERoundingMode} (sign : Bool) {n d : ℕ} (e : ℤ) (hn : n ≠ 0)
    (hd : d ≠ 0) {v : Model fmt}
    (hvalue : toReal v = roundAt fmt (signedScaledRatToReal sign n d e) mode) :
    rationalIsTinyAfterRoundingScaled fmt mode sign n d e v = true ↔
      AlgebraicRounding.TinyAfterRounding fmt (mode.magnitudeRounding sign)
        (scaledRatToReal n d e) := by
  have hpos := scaledRatToReal_pos n d e hn hd
  have hsub : isTinyAfterRounding v = true → AlgebraicRounding.TinyAfterRounding fmt
      (mode.magnitudeRounding sign) (scaledRatToReal n d e) := fun hv => by
    have hlt := abs_toReal_lt_of_isTiny hv
    rw [hvalue] at hlt
    exact AlgebraicRounding.TinyAfterRounding.of_roundsBelowNormal
      ((AlgebraicRounding.abs_roundAt_lt_minNormal_iff (fmt := fmt) mode sign hpos).mp hlt)
  rw [rationalIsTinyAfterRoundingScaled_eq_true_iff fmt mode sign n d e v hd]
  cases hv : isTinyAfterRounding v
  · cases mode <;> cases sign <;>
      simp [AlgebraicRounding.TinyAfterRounding, IEEERoundingMode.magnitudeRounding,
        IEEERoundingMode.roundsAwayFromZero]
  · simpa using hsub hv

/-- FloatLib rounds a nonzero rational once. -/
theorem delivers_rational (h : fmt.isIEEE = true) (sign : Bool) {n d : ℕ} (e : ℤ) (hn : n ≠ 0)
    (hd : d ≠ 0) {op : IEEERoundingMode → IEEEOutcome fmt}
    (hvalue : ∀ m, (op m).value = Internal.Directed.roundRatScaled fmt m sign n d e)
    (hstatus : ∀ m, (op m).status =
      rationalRoundingStatusScaled fmt m sign n d e (op m).value) :
    Delivers (signedScaledRatToReal sign n d e) op := by
  have hpos := scaledRatToReal_pos n d e hn hd
  have hneg : decide (signedScaledRatToReal sign n d e < 0) = sign := by
    cases sign <;> simp [signedScaledRatToReal, hpos, hpos.le]
  have habs := abs_signedScaledRatToReal sign n d e
  have hround (m : IEEERoundingMode) := hvalue m ▸ roundRatScaled_roundsTo h m sign e hn hd
  suffices hs : ∀ m, (op m).status.invalid = false ∧ (op m).status.divideByZero = false ∧
      ((op m).status.overflow = true ↔
        toReal (posMaxFinite fmt) < |roundAt fmt (signedScaledRatToReal sign n d e) m|) ∧
      ((op m).status.inexact = true ↔
        toReal (posMaxFinite fmt) < |roundAt fmt (signedScaledRatToReal sign n d e) m| ∨
          roundAt fmt (signedScaledRatToReal sign n d e) m ≠ signedScaledRatToReal sign n d e) ∧
      ((op m).status.underflow = true ↔
        ¬ toReal (posMaxFinite fmt) < |roundAt fmt (signedScaledRatToReal sign n d e) m| ∧
          roundAt fmt (signedScaledRatToReal sign n d e) m ≠ signedScaledRatToReal sign n d e ∧
          AlgebraicRounding.TinyAfterRounding fmt (m.magnitudeRounding sign)
            (scaledRatToReal n d e)) from
    ⟨fun m => by rw [hneg]; exact hround m, fun m => (hs m).1, fun m => (hs m).2.1,
      fun m => (hs m).2.2.1, fun m => (hs m).2.2.2.1,
      fun m => by rw [hneg, habs]; exact (hs m).2.2.2.2⟩
  intro m
  have hover := rationalRoundingOverflowsScaled_iff (fmt := fmt) m sign e hn hd
  rw [hstatus]
  unfold rationalRoundingStatusScaled
  by_cases hbeyond :
      toReal (posMaxFinite fmt) < |roundAt fmt (signedScaledRatToReal sign n d e) m|
  · rw [ite_eq_left (hover.mpr hbeyond)]
    simp [hbeyond]
  · obtain ⟨hfinite, hreal⟩ := (hround m).finite (not_lt.mp hbeyond)
    have htiny := rationalIsTiny_iff sign e hn hd hreal
    rw [ite_eq_right (mt hover.mp hbeyond), dite_eq_left hfinite]
    have hcmp : (!(rationalEqualsDyadicScaled sign n d e (finiteDyadic _ hfinite))) = true ↔
        roundAt fmt (signedScaledRatToReal sign n d e) m ≠ signedScaledRatToReal sign n d e := by
      unfold rationalEqualsDyadicScaled
      rw [compareDyadicScaled?_eq_compare sign n d e _ hd, ← toReal_eq_toReal_finiteDyadic hfinite,
        hreal, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, Option.some.injEq,
        compare_eq_iff_eq]
      exact ne_comm
    simp only [hbeyond, Bool.and_eq_true, htiny, hcmp, false_or, not_false_eq_true, true_and,
      Bool.false_eq_true, and_comm]

end FloatLib.HardwareFloat
