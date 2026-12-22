/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.DecimalInterchange.Transcendentals.Certified.Runtime
public import FloatLib.Floats.Formats.DecimalInterchange.Transcendentals.Enclosure.Proof
public import FloatLib.Floats.Formats.DecimalInterchange.Transcendentals.Recommended.Proof
public import FloatLib.Numerics.Exact.Elementary.Proof
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Real rounding certificates for decimal exp-minus-one and log-plus-one

Whenever these kernels return a datum, it is valid and finite, and its real value is the radix-ten
Flocq nearest-even rounding of the exact real function. That's all the theorems fix. They don't
say which member of the cohort comes back or what sign a zero result has, apart from the zero of
a zero operand below. The conclusions follow from rational enclosure bounds and the decimal
projection bridge, whether or not refinement eventually succeeds.

So these are partial-correctness theorems. They describe a result whenever the kernel returns
`some`, and no theorem says which inputs succeed. The one success we prove is at a valid zero,
which gives the zero of its sign at quantum exponent `0` brought into the quantum range of the
format: `expm1_of_isZero` and `logp1_of_isZero`.

The datum interfaces require a valid finite input, give a valid zero the zero of its sign at
quantum exponent `0` brought into the range, and reject the logarithm's excluded domain. None of
these statements assumes quantum zero lies in the destination range.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange.Transcendentals.Certified

open FloatLib.Numerics
open FloatLib.Floats.Certified
open BinaryInterchange.Model.Transcendentals.CorrectlyRounded (UnaryFunction)

private theorem log_ten_bounds : (2 : ℝ) < Real.log 10 ∧ Real.log 10 < 3 := by
  rw [Real.log_ten_eq]
  constructor
  · linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  · linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

private theorem tail_lt_exp {f : Format} {argument : ℚ}
    (hargument : expm1TailArgumentBound f ≤ argument) :
    (expm1TailBound f : ℝ) < Real.exp (argument : ℝ) := by
  have hexponent : -(f.precision : ℝ) - 1 < 0 := by
    have : 0 ≤ (f.precision : ℝ) := Nat.cast_nonneg _
    linarith
  simp only [expm1TailArgumentBound] at hargument
  simp only [expm1TailBound, Rat.cast_zpow, Rat.cast_ofNat]
  rw [← Real.log_lt_iff_lt_exp (by positivity), Real.log_zpow]
  push_cast
  calc
    (-(f.precision : ℝ) - 1) * Real.log 10 <
        (-(f.precision : ℝ) - 1) * 2 :=
      mul_lt_mul_of_neg_left log_ten_bounds.1 hexponent
    _ = 2 * (-(f.precision : ℝ) - 1) := by ring
    _ ≤ (argument : ℝ) := by exact_mod_cast hargument

private theorem exp_lt_upper {f : Format} {argument : ℚ}
    (hargument : argument ≤ expm1UpperArgumentBound f) :
    Real.exp (argument : ℝ) < (expm1UpperBound f + 1 : ℚ) := by
  let exponent := f.maxQuantum + (f.precision : ℤ)
  change argument ≤ ((if 0 ≤ exponent then 2 * exponent else 3 * exponent : ℤ) : ℚ)
    at hargument
  have hbound : (argument : ℝ) ≤ (exponent : ℝ) * Real.log 10 := by
    by_cases hexponent : 0 ≤ exponent
    · have hnonneg : (0 : ℝ) ≤ (exponent : ℝ) := by exact_mod_cast hexponent
      have hargument' : (argument : ℝ) ≤ 2 * (exponent : ℝ) := by
        rw [ite_eq_left hexponent] at hargument
        exact_mod_cast hargument
      exact hargument'.trans (by nlinarith [log_ten_bounds.1])
    · have hneg : (exponent : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hexponent
      have hargument' : (argument : ℝ) ≤ 3 * (exponent : ℝ) := by
        rw [ite_eq_right hexponent] at hargument
        exact_mod_cast hargument
      exact hargument'.trans (by nlinarith [log_ten_bounds.2])
  have hexp : Real.exp (argument : ℝ) ≤ (expm1UpperBound f : ℝ) := by
    simp only [expm1UpperBound, Rat.cast_zpow, Rat.cast_ofNat]
    rw [← Real.le_log_iff_exp_le (by positivity), Real.log_zpow]
    exact hbound
  push_cast
  linarith

/-- The cheap argument screen of the tail guard is implied by the exact exponential comparison. -/
private theorem expTail_guard_iff (f : Format) (argument : ℚ) :
    (argument < expm1TailArgumentBound f ∧
      ElementaryComparison.compareExp argument (expm1TailBound f) ≠ .gt) ↔
      ElementaryComparison.compareExp argument (expm1TailBound f) ≠ .gt :=
  and_iff_right_of_imp fun hcompare => by
    by_contra hargument
    apply hcompare
    rw [ElementaryComparison.compareExp_eq_real, cmp_eq_gt_iff]
    exact tail_lt_exp (le_of_not_gt hargument)

/-- The cheap argument screen of the overflow guard is implied by the exact exponential
comparison. -/
private theorem expUpper_guard_iff (f : Format) (argument : ℚ) :
    (expm1UpperArgumentBound f < argument ∧
      ElementaryComparison.compareExp argument (expm1UpperBound f + 1) ≠ .lt) ↔
      ElementaryComparison.compareExp argument (expm1UpperBound f + 1) ≠ .lt :=
  and_iff_right_of_imp fun hcompare => by
    by_contra hargument
    apply hcompare
    rw [ElementaryComparison.compareExp_eq_real, cmp_eq_lt_iff]
    exact exp_lt_upper (le_of_not_gt hargument)

private theorem expm1Rat_eq_guarded (f : Format) (argument : ℚ) (budget : Budget) :
    expm1Rat f argument budget =
      if argument = 0 then Enclosure.round? f (RationalInterval.point 0)
      else if ElementaryComparison.compareExp argument (expm1TailBound f) ≠ .gt then
        Enclosure.round? f (expm1TailInterval f)
      else if ElementaryComparison.compareExp argument (expm1UpperBound f + 1) ≠ .lt then
        none
      else
        refine f
          (fun degree precision => (FloatLib.Numerics.Enclosure.BinaryGrid.exp
            argument degree precision).sub
            (RationalInterval.point 1))
          (max 1 budget.initialDegree)
          (FloatLib.Numerics.Enclosure.BinaryGrid.expPrecision
            (f.coefficientBound.log2 + 1) argument (max 1 budget.initialDegree) true)
          budget.maxAttempts := by
  simp only [expm1Rat, expTail_guard_iff, expUpper_guard_iff]

private theorem exists_enclosure_of_refine_eq_some {f : Format}
    {enclose : Nat → Nat → RationalInterval} {target : ℝ}
    (hcontains : ∀ degree precision, (enclose degree precision).Contains target)
    {degree precision steps : Nat} {result : Datum}
    (hresult : refine f enclose degree precision steps = some result) :
    ∃ interval : RationalInterval,
      interval.Contains target ∧ Enclosure.round? f interval = some result := by
  obtain ⟨degree, precision, haccept⟩ := RationalInterval.exists_of_refine_eq_some hresult
  exact ⟨enclose degree precision, hcontains degree precision, haccept⟩

/-- A successful exponential-minus-one kernel took one of three paths, each with its real meaning:
the exact zero, the negative tail (where `exp argument` is at most the tail bound), or the refined
search below the overflow screen. The overflow screen itself never succeeds. -/
private theorem expm1Rat_cases_of_eq_some {f : Format}
    {argument : ℚ} {budget : Budget} {result : Datum}
    (hresult : expm1Rat f argument budget = some result) :
    (argument = 0 ∧ Enclosure.round? f (RationalInterval.point 0) = some result) ∨
      (Real.exp (argument : ℝ) ≤ expm1TailBound f ∧
        Enclosure.round? f (expm1TailInterval f) = some result) ∨
      (Real.exp (argument : ℝ) < (expm1UpperBound f + 1 : ℚ) ∧
        ∃ degree precision, refine f
          (fun degree precision => (FloatLib.Numerics.Enclosure.BinaryGrid.exp
            argument degree precision).sub (RationalInterval.point 1))
          degree precision budget.maxAttempts = some result) := by
  rw [expm1Rat_eq_guarded] at hresult
  split at hresult
  · exact Or.inl ⟨‹_›, hresult⟩
  · split at hresult
    · rename_i hsmall
      simp only [ElementaryComparison.compareExp_eq_real, ne_eq, cmp_eq_gt_iff] at hsmall
      exact Or.inr (Or.inl ⟨le_of_not_gt hsmall, hresult⟩)
    · split at hresult
      · simp at hresult
      · rename_i hlarge
        have hlt :
            ElementaryComparison.compareExp argument (expm1UpperBound f + 1) = .lt :=
          of_not_not hlarge
        rw [ElementaryComparison.compareExp_eq_real, cmp_eq_lt_iff] at hlt
        exact Or.inr (Or.inr ⟨hlt, _, _, hresult⟩)

private theorem exists_enclosure_of_expm1Rat_eq_some {f : Format}
    {argument : ℚ} {budget : Budget} {result : Datum}
    (hresult : expm1Rat f argument budget = some result) :
    ∃ interval : RationalInterval, interval.Contains (Real.exp (argument : ℝ) - 1) ∧
      Enclosure.round? f interval = some result := by
  rcases expm1Rat_cases_of_eq_some hresult with
    ⟨hzero, hround⟩ | ⟨hsmall, hround⟩ | ⟨-, _, _, hround⟩
  · exact ⟨RationalInterval.point 0,
      by simpa [hzero] using RationalInterval.contains_point (0 : ℚ), hround⟩
  · have hexp :
        RationalInterval.Contains ⟨0, expm1TailBound f⟩ (Real.exp (argument : ℝ)) :=
      ⟨by simpa using (Real.exp_pos (argument : ℝ)).le, hsmall⟩
    exact ⟨expm1TailInterval f, by
      simpa [expm1TailInterval] using
        RationalInterval.contains_sub hexp (RationalInterval.contains_point 1), hround⟩
  · refine exists_enclosure_of_refine_eq_some ?_ hround
    intro degree precision
    simpa using RationalInterval.contains_sub
      (FloatLib.Numerics.Enclosure.BinaryGrid.contains_exp argument degree _)
      (RationalInterval.contains_point 1)

private theorem exists_enclosure_of_logp1Rat_eq_some {f : Format}
    {argument : ℚ} {budget : Budget} {result : Datum}
    (hresult : logp1Rat f argument budget = some result) :
    ∃ interval : RationalInterval, interval.Contains (Real.log (1 + (argument : ℝ))) ∧
      Enclosure.round? f interval = some result := by
  rw [logp1Rat] at hresult
  split at hresult
  · simp at hresult
  · rename_i hdomain
    split at hresult
    · rename_i hzero
      exact ⟨RationalInterval.point 0,
        by simpa [hzero] using RationalInterval.contains_point (0 : ℚ), hresult⟩
    · refine exists_enclosure_of_refine_eq_some ?_ hresult
      intro degree precision
      have hpositive : 0 < 1 + argument := by linarith [lt_of_not_ge hdomain]
      simpa only [Rat.cast_add, Rat.cast_one] using
        FloatLib.Numerics.Enclosure.BinaryGrid.contains_log (1 + argument) degree _ hpositive

/-- An accepted rational-input exponential-minus-one result is valid in the destination format. -/
theorem valid_of_expm1Rat_eq_some {f : Format}
    {argument : ℚ} {budget : Budget} {result : Datum}
    (hresult : expm1Rat f argument budget = some result) : result.Valid f := by
  obtain ⟨_, _, haccept⟩ := exists_enclosure_of_expm1Rat_eq_some hresult
  exact Enclosure.valid_of_round?_eq_some haccept

/-- An accepted rational-input exponential-minus-one result is finite. -/
theorem isFinite_of_expm1Rat_eq_some {f : Format}
    {argument : ℚ} {budget : Budget} {result : Datum}
    (hresult : expm1Rat f argument budget = some result) : result.isFinite = true := by
  obtain ⟨_, _, haccept⟩ := exists_enclosure_of_expm1Rat_eq_some hresult
  exact Enclosure.isFinite_of_round?_eq_some haccept

/-- Acceptance certifies the single real rounding of `exp argument - 1`. -/
theorem toReal_of_expm1Rat_eq_some {f : Format}
    {argument : ℚ} {budget : Budget} {result : Datum}
    (hresult : expm1Rat f argument budget = some result) :
    toReal result = roundAt f (Real.exp (argument : ℝ) - 1) := by
  obtain ⟨_, hcontains, haccept⟩ := exists_enclosure_of_expm1Rat_eq_some hresult
  exact Enclosure.toReal_eq_roundAt_of_round?_eq_some hcontains haccept

/-- An accepted rational-input logarithm-plus-one result is valid in the destination format. -/
theorem valid_of_logp1Rat_eq_some {f : Format}
    {argument : ℚ} {budget : Budget} {result : Datum}
    (hresult : logp1Rat f argument budget = some result) : result.Valid f := by
  obtain ⟨_, _, haccept⟩ := exists_enclosure_of_logp1Rat_eq_some hresult
  exact Enclosure.valid_of_round?_eq_some haccept

/-- An accepted rational-input logarithm-plus-one result is finite. -/
theorem isFinite_of_logp1Rat_eq_some {f : Format}
    {argument : ℚ} {budget : Budget} {result : Datum}
    (hresult : logp1Rat f argument budget = some result) : result.isFinite = true := by
  obtain ⟨_, _, haccept⟩ := exists_enclosure_of_logp1Rat_eq_some hresult
  exact Enclosure.isFinite_of_round?_eq_some haccept

/-- Acceptance certifies the single real rounding of `log (1 + argument)`. -/
theorem toReal_of_logp1Rat_eq_some {f : Format}
    {argument : ℚ} {budget : Budget} {result : Datum}
    (hresult : logp1Rat f argument budget = some result) :
    toReal result = roundAt f (Real.log (1 + (argument : ℝ))) := by
  obtain ⟨_, hcontains, haccept⟩ := exists_enclosure_of_logp1Rat_eq_some hresult
  exact Enclosure.toReal_eq_roundAt_of_round?_eq_some hcontains haccept

/-- The logarithm kernel rejects every rational argument at or below minus one. -/
theorem logp1Rat_eq_none_of_le_neg_one (f : Format) {argument : ℚ}
    (hdomain : argument ≤ -1) (budget : Budget) :
    logp1Rat f argument budget = none := by
  simp [logp1Rat, hdomain]

/-- Rational logarithm acceptance implies the true domain condition. -/
theorem neg_one_lt_of_logp1Rat_eq_some {f : Format}
    {argument : ℚ} {budget : Budget} {result : Datum}
    (hresult : logp1Rat f argument budget = some result) : -1 < argument := by
  by_contra h
  rw [logp1Rat_eq_none_of_le_neg_one f (le_of_not_gt h) budget] at hresult
  cases hresult

private theorem isFinite_of_toRat?_eq_some {input : Datum} {argument : ℚ}
    (hinput : input.toRat? = some argument) : input.isFinite = true := by
  cases input <;> simp_all [Datum.isFinite, Datum.toRat?]

private theorem input_cases_of_expm1_eq_some {f : Format}
    {input result : Datum} {budget : Budget}
    (hresult : expm1 f input budget = some result) :
    input.Valid f ∧ (input.isZero = true ∧
        result = .finite input.isSignMinus 0 (max f.minQuantum (min 0 f.maxQuantum)) ∨
      ∃ argument : ℚ, input.toRat? = some argument ∧
        expm1Rat f argument budget = some result) := by
  simpa using onFinite_cases hresult

private theorem input_cases_of_logp1_eq_some {f : Format}
    {input result : Datum} {budget : Budget}
    (hresult : logp1 f input budget = some result) :
    input.Valid f ∧ (input.isZero = true ∧
        result = .finite input.isSignMinus 0 (max f.minQuantum (min 0 f.maxQuantum)) ∨
      ∃ argument : ℚ, input.toRat? = some argument ∧
        logp1Rat f argument budget = some result) := by
  simpa using onFinite_cases hresult

/-- A successful datum-input exponential-minus-one call had a valid input. -/
theorem valid_input_of_expm1_eq_some {f : Format}
    {input result : Datum} {budget : Budget}
    (hresult : expm1 f input budget = some result) : input.Valid f :=
  (input_cases_of_expm1_eq_some hresult).1

/-- A successful datum-input logarithm-plus-one call had a valid input. -/
theorem valid_input_of_logp1_eq_some {f : Format}
    {input result : Datum} {budget : Budget}
    (hresult : logp1 f input budget = some result) : input.Valid f :=
  (input_cases_of_logp1_eq_some hresult).1

/-- Exponential-minus-one acceptance excludes infinities and NaNs as inputs. -/
theorem isFinite_input_of_expm1_eq_some {f : Format}
    {input result : Datum} {budget : Budget}
    (hresult : expm1 f input budget = some result) : input.isFinite = true := by
  rcases (input_cases_of_expm1_eq_some hresult).2 with
    ⟨hzero, _⟩ | ⟨_, hinput, _⟩
  · exact (zero_facts hzero).1
  · exact isFinite_of_toRat?_eq_some hinput

/-- Logarithm-plus-one acceptance excludes infinities and NaNs as inputs. -/
theorem isFinite_input_of_logp1_eq_some {f : Format}
    {input result : Datum} {budget : Budget}
    (hresult : logp1 f input budget = some result) : input.isFinite = true := by
  rcases (input_cases_of_logp1_eq_some hresult).2 with
    ⟨hzero, _⟩ | ⟨_, hinput, _⟩
  · exact (zero_facts hzero).1
  · exact isFinite_of_toRat?_eq_some hinput

/-- Every accepted exponential-minus-one datum is representable at the destination. -/
theorem valid_of_expm1_eq_some {f : Format}
    {input result : Datum} {budget : Budget}
    (hresult : expm1 f input budget = some result) : result.Valid f := by
  obtain ⟨-, ⟨_, hzero⟩ | ⟨_, _, hvalue⟩⟩ :=
    input_cases_of_expm1_eq_some hresult
  · rw [hzero]
    exact Datum.valid_clampedZero f _ 0
  · exact valid_of_expm1Rat_eq_some hvalue

/-- Every accepted logarithm-plus-one datum is representable at the destination. -/
theorem valid_of_logp1_eq_some {f : Format}
    {input result : Datum} {budget : Budget}
    (hresult : logp1 f input budget = some result) : result.Valid f := by
  obtain ⟨-, ⟨_, hzero⟩ | ⟨_, _, hvalue⟩⟩ :=
    input_cases_of_logp1_eq_some hresult
  · rw [hzero]
    exact Datum.valid_clampedZero f _ 0
  · exact valid_of_logp1Rat_eq_some hvalue

/-- Every accepted exponential-minus-one result is finite, the zero of a zero operand included. -/
theorem isFinite_of_expm1_eq_some {f : Format}
    {input result : Datum} {budget : Budget}
    (hresult : expm1 f input budget = some result) : result.isFinite = true := by
  rcases (input_cases_of_expm1_eq_some hresult).2 with
    ⟨_, hzero⟩ | ⟨_, _, hvalue⟩
  · rw [hzero]
    rfl
  · exact isFinite_of_expm1Rat_eq_some hvalue

/-- Every accepted logarithm-plus-one result is finite, the zero of a zero operand included. -/
theorem isFinite_of_logp1_eq_some {f : Format}
    {input result : Datum} {budget : Budget}
    (hresult : logp1 f input budget = some result) : result.isFinite = true := by
  rcases (input_cases_of_logp1_eq_some hresult).2 with
    ⟨_, hzero⟩ | ⟨_, _, hvalue⟩
  · rw [hzero]
    rfl
  · exact isFinite_of_logp1Rat_eq_some hvalue

/-- The real value of a returned exponential-minus-one datum is the nearest-even rounding of the
exact real target. -/
theorem toReal_of_expm1_eq_some {f : Format}
    {input result : Datum} {budget : Budget}
    (hresult : expm1 f input budget = some result) :
    toReal result = roundAt f (Real.exp (toReal input) - 1) := by
  rcases (input_cases_of_expm1_eq_some hresult).2 with
    ⟨hzero, hresultZero⟩ | ⟨_, hinput, hvalue⟩
  · rw [(zero_facts (input := result) (by rw [hresultZero]; rfl)).2, (zero_facts hzero).2]
    simp
  · rw [toReal_of_toRat?_eq_some hinput]
    exact toReal_of_expm1Rat_eq_some hvalue

/-- The real value of a returned logarithm-plus-one datum is the nearest-even rounding of the exact
real target. -/
theorem toReal_of_logp1_eq_some {f : Format}
    {input result : Datum} {budget : Budget}
    (hresult : logp1 f input budget = some result) :
    toReal result = roundAt f (Real.log (1 + toReal input)) := by
  rcases (input_cases_of_logp1_eq_some hresult).2 with
    ⟨hzero, hresultZero⟩ | ⟨_, hinput, hvalue⟩
  · rw [(zero_facts (input := result) (by rw [hresultZero]; rfl)).2, (zero_facts hzero).2]
    simp
  · rw [toReal_of_toRat?_eq_some hinput]
    exact toReal_of_logp1Rat_eq_some hvalue

/-- Every accepted logarithm-plus-one input lies strictly above the singularity at minus one. -/
theorem neg_one_lt_of_logp1_eq_some {f : Format}
    {input result : Datum} {budget : Budget}
    (hresult : logp1 f input budget = some result) : -1 < toReal input := by
  rcases (input_cases_of_logp1_eq_some hresult).2 with
    ⟨hzero, _⟩ | ⟨_, hinput, hvalue⟩
  · rw [(zero_facts hzero).2]
    norm_num
  · rw [toReal_of_toRat?_eq_some hinput]
    exact_mod_cast neg_one_lt_of_logp1Rat_eq_some hvalue

/-- In any decimal format and for any budget, a returned unary certificate is valid, finite,
and denotes the nearest-even rounding of the real target. No success is assumed on other inputs. -/
theorem applyUnary_spec {f : Format} {function : UnaryFunction} {input result : Datum}
    {budget : Budget} (h : applyUnary f function input budget = some result) :
    result.Valid f ∧ result.isFinite = true ∧
      toReal result = roundAt f (function.real (toReal input)) := by
  cases function with
  | recommended member => exact applyExpr_spec (function := .recommended member) h
  | exp => exact applyExpr_spec (function := .exp) h
  | log => exact applyExpr_spec (function := .log) h
  | expm1 =>
    exact ⟨valid_of_expm1_eq_some h, isFinite_of_expm1_eq_some h, toReal_of_expm1_eq_some h⟩
  | logp1 =>
    exact ⟨valid_of_logp1_eq_some h, isFinite_of_logp1_eq_some h, by
      simpa only [UnaryFunction.real, add_comm (toReal input)] using toReal_of_logp1_eq_some h⟩

/-- A successful unary result is nearest among the representable points of the decimal grid. -/
theorem nearest_of_applyUnary_eq_some {f : Format} {function : UnaryFunction} {input result : Datum}
    {budget : Budget} (h : applyUnary f function input budget = some result) :
    Flocq.RoundNearestPoint (Flocq.GenericRepresentable decimalRadix (fexpOf f))
      (function.real (toReal input)) (toReal result) := by
  rw [(applyUnary_spec h).2.2]
  exact roundAt_nearest f _

/-- A successful unary result is within half a decimal ulp of the exact target. -/
theorem error_le_half_ulp_of_applyUnary_eq_some {f : Format} {function : UnaryFunction}
    {input result : Datum} {budget : Budget}
    (h : applyUnary f function input budget = some result) :
    |toReal result - function.real (toReal input)| ≤
      Flocq.ulp decimalRadix (fexpOf f) (function.real (toReal input)) / 2 := by
  rw [(applyUnary_spec h).2.2]
  exact roundAt_error_le_half_ulp f _

/-- The exponential-minus-one certificate includes a nearest-point property on the real grid. -/
theorem nearest_of_expm1_eq_some {f : Format}
    {input result : Datum} {budget : Budget}
    (hresult : expm1 f input budget = some result) :
    Flocq.RoundNearestPoint (Flocq.GenericRepresentable decimalRadix (fexpOf f))
      (Real.exp (toReal input) - 1) (toReal result) :=
  nearest_of_applyUnary_eq_some (function := .expm1) hresult

/-- The logarithm-plus-one certificate includes a nearest-point property on the real grid. -/
theorem nearest_of_logp1_eq_some {f : Format}
    {input result : Datum} {budget : Budget}
    (hresult : logp1 f input budget = some result) :
    Flocq.RoundNearestPoint (Flocq.GenericRepresentable decimalRadix (fexpOf f))
      (Real.log (1 + toReal input)) (toReal result) := by
  simpa only [UnaryFunction.real, add_comm (toReal input)] using
    nearest_of_applyUnary_eq_some (function := .logp1) hresult

/-- The accepted exponential-minus-one result differs from its real target by at most half a ULP. -/
theorem error_le_half_ulp_of_expm1_eq_some {f : Format}
    {input result : Datum} {budget : Budget}
    (hresult : expm1 f input budget = some result) :
    |toReal result - (Real.exp (toReal input) - 1)| ≤
      Flocq.ulp decimalRadix (fexpOf f) (Real.exp (toReal input) - 1) / 2 :=
  error_le_half_ulp_of_applyUnary_eq_some (function := .expm1) hresult

/-- The accepted logarithm-plus-one result differs from its real target by at most half a ULP. -/
theorem error_le_half_ulp_of_logp1_eq_some {f : Format}
    {input result : Datum} {budget : Budget}
    (hresult : logp1 f input budget = some result) :
    |toReal result - Real.log (1 + toReal input)| ≤
      Flocq.ulp decimalRadix (fexpOf f) (Real.log (1 + toReal input)) / 2 := by
  simpa only [UnaryFunction.real, add_comm (toReal input)] using
    error_le_half_ulp_of_applyUnary_eq_some (function := .logp1) hresult

/-- A valid zero of either sign gives the zero of its sign at quantum exponent `0` brought into
the quantum range of the format, independently of the refinement budget. -/
theorem expm1_of_isZero {f : Format} {input : Datum}
    (hvalid : input.Valid f) (hzero : input.isZero = true) (budget : Budget) :
    expm1 f input budget =
      some (.finite input.isSignMinus 0 (max f.minQuantum (min 0 f.maxQuantum))) := by
  simp [expm1, onFinite, hvalid, hzero, preferredCohort_zero]

/-- A valid zero of either sign gives the zero of its sign at quantum exponent `0` brought into
the quantum range of the format under logarithm-plus-one, independently of the refinement
budget. -/
theorem logp1_of_isZero {f : Format} {input : Datum}
    (hvalid : input.Valid f) (hzero : input.isZero = true) (budget : Budget) :
    logp1 f input budget =
      some (.finite input.isSignMinus 0 (max f.minQuantum (min 0 f.maxQuantum))) := by
  simp [logp1, onFinite, hvalid, hzero, preferredCohort_zero]

/-- Exponential-minus-one rejects invalid decimal representations. -/
theorem expm1_eq_none_of_not_valid {f : Format} {input : Datum}
    (hvalid : ¬input.Valid f) (budget : Budget) : expm1 f input budget = none := by
  simp [expm1, onFinite, hvalid]

/-- Logarithm-plus-one rejects invalid decimal representations. -/
theorem logp1_eq_none_of_not_valid {f : Format} {input : Datum}
    (hvalid : ¬input.Valid f) (budget : Budget) : logp1 f input budget = none := by
  simp [logp1, onFinite, hvalid]

/-- Exponential-minus-one rejects every infinity and NaN. -/
theorem expm1_eq_none_of_not_isFinite {f : Format} {input : Datum}
    (hfinite : input.isFinite = false) (budget : Budget) :
    expm1 f input budget = none := by
  cases input <;> simp_all [Datum.isFinite, expm1, onFinite, Datum.isZero, Datum.toRat?]

/-- Logarithm-plus-one rejects every infinity and NaN. -/
theorem logp1_eq_none_of_not_isFinite {f : Format} {input : Datum}
    (hfinite : input.isFinite = false) (budget : Budget) :
    logp1 f input budget = none := by
  cases input <;> simp_all [Datum.isFinite, logp1, onFinite, Datum.isZero, Datum.toRat?]

/-- The datum logarithm interface rejects the real domain at and below minus one. -/
theorem logp1_eq_none_of_le_neg_one {f : Format} {input : Datum}
    (hdomain : toReal input ≤ -1) (budget : Budget) :
    logp1 f input budget = none := by
  cases hresult : logp1 f input budget with
  | none => rfl
  | some result =>
      exact (not_lt_of_ge hdomain (neg_one_lt_of_logp1_eq_some hresult)).elim

/-- No direct enclosure search is performed with a zero attempt budget. -/
@[simp] theorem refine_zero (f : Format) (enclose : Nat → Nat → RationalInterval)
    (degree precision : Nat) :
    refine f enclose degree precision 0 = none := rfl

/-- A nonzero logarithm argument with no refinement attempts returns `none`. -/
theorem logp1Rat_eq_none_of_no_steps (f : Format) {argument : ℚ}
    (hzero : argument ≠ 0) (degree : Nat) :
    logp1Rat f argument { initialDegree := degree, maxAttempts := 0 } = none := by
  simp [logp1Rat, hzero, refine]

/-- The exponential tail comparison uses a strictly positive rational bound. -/
theorem expm1TailBound_pos (f : Format) : 0 < expm1TailBound f :=
  zpow_pos (by norm_num) _

/-- The tail bound stays below one at every descriptor precision. -/
theorem expm1TailBound_lt_one (f : Format) : expm1TailBound f < 1 :=
  zpow_lt_one_of_neg₀ (by norm_num) (by omega)

/-- The overflow cutoff is positive even when all allowed quanta are negative. -/
theorem expm1UpperBound_pos (f : Format) : 0 < expm1UpperBound f :=
  zpow_pos (by norm_num) _

/-- Exponential-minus-one acceptance implies the real target lies below the overflow cutoff. -/
theorem lt_upperBound_of_expm1Rat_eq_some {f : Format}
    {argument : ℚ} {budget : Budget} {result : Datum}
    (hresult : expm1Rat f argument budget = some result) :
    Real.exp (argument : ℝ) - 1 < (expm1UpperBound f : ℝ) := by
  have hupper : 0 < (expm1UpperBound f : ℝ) := by
    exact_mod_cast expm1UpperBound_pos f
  rcases expm1Rat_cases_of_eq_some hresult with
    ⟨hzero, -⟩ | ⟨hsmall, -⟩ | ⟨hlarge, -⟩
  · simpa [hzero] using hupper
  · have htail : (expm1TailBound f : ℝ) < 1 := by
      exact_mod_cast expm1TailBound_lt_one f
    linarith
  · simp only [Rat.cast_add, Rat.cast_one] at hlarge
    linarith

/-- Real results beyond the finite-range cutoff are rejected for every search budget. -/
theorem expm1Rat_eq_none_of_upperBound_le {f : Format} {argument : ℚ}
    (hlarge : (expm1UpperBound f : ℝ) ≤ Real.exp (argument : ℝ) - 1)
    (budget : Budget) : expm1Rat f argument budget = none := by
  cases hresult : expm1Rat f argument budget with
  | none => rfl
  | some result =>
      exact (not_lt_of_ge hlarge (lt_upperBound_of_expm1Rat_eq_some hresult)).elim

/-- Outside the exact-zero and negative-tail shortcuts, a zero search budget returns `none`. -/
theorem expm1Rat_eq_none_of_no_steps (f : Format) {argument : ℚ}
    (hzero : argument ≠ 0)
    (htail : ElementaryComparison.compareExp argument (expm1TailBound f) = .gt)
    (degree : Nat) :
    expm1Rat f argument { initialDegree := degree, maxAttempts := 0 } = none := by
  simp [expm1Rat, hzero, htail, refine]

end FloatLib.Floats.Formats.DecimalInterchange.Transcendentals.Certified
