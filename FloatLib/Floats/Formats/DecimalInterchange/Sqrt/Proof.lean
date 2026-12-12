/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/
module

public import FloatLib.Floats.Formats.DecimalInterchange.Algebraic.Root.Proof
public import FloatLib.Floats.Formats.DecimalInterchange.Sqrt.GridProof -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.DecimalInterchange.Sqrt.ScaleProof -- shake: keep (public reexport)

/-!
# Decimal square-root value, range, and error

Carry normalization keeps the rounded root, and preferred-cohort selection keeps its value. The
numerical bound compares the returned rational datum with the real square root, and inexactness is
decided by an exact squaring equality.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange

/-- On the grid `sqrtQuantum` selects, the rounded square-root coefficient is at most the
coefficient bound, so only a carry can reach `10 ^ precision`. -/
theorem sqrtRound_le_coefficientBound (f : Format) (mode : RoundingMode)
    {x : ℚ} (hx : 0 ≤ x) :
    mode.sqrtRound (x / (10 : ℚ) ^ (2 * sqrtQuantum f x)) ≤ f.coefficientBound :=
  rootRound_le_coefficientBound f mode false (degree := 2) (by decide) hx

/-- After the power-of-ten carry, the rounded square-root coefficient fits the format's precision.
-/
theorem sqrtPair_coefficient_lt (f : Format) (mode : RoundingMode)
    {x : ℚ} (hx : 0 ≤ x) : (sqrtPair f mode x).1 < f.coefficientBound :=
  rootPair_coefficient_lt f mode false (degree := 2) (by decide) hx

/-- The quantum of a rounded square root is never below the format's least quantum. -/
theorem sqrtPair_quantum_ge_min (f : Format) (mode : RoundingMode) (x : ℚ) :
    f.minQuantum ≤ (sqrtPair f mode x).2 :=
  rootPair_quantum_ge_min f mode false 2 x

/-- Decimal carry normalization does not change the rounded numerical root. -/
theorem sqrtPair_value (f : Format) (mode : RoundingMode) (x : ℚ) :
    ((sqrtPair f mode x).1 : ℚ) * (10 : ℚ) ^ (sqrtPair f mode x).2 =
      (mode.sqrtRound (x / (10 : ℚ) ^ (2 * sqrtQuantum f x)) : ℚ) *
        (10 : ℚ) ^ sqrtQuantum f x :=
  rootPair_value f mode false 2 x

/-- For a nonnegative radicand, the square-root rounder delivers a valid datum of the format,
overflow results included. -/
theorem sqrtMagnitude_valid (f : Format) (mode : RoundingMode)
    {x : ℚ} (hx : 0 ≤ x) (preferred : Int) :
    (sqrtMagnitude f mode x preferred).value.Valid f :=
  rootMagnitude_valid f mode false (degree := 2) (by decide) hx preferred

/-- Away from negative zero, the degree-two integer root and the square root agree, including
exception flags. The square root preserves a negative zero; the even-degree root clears its sign. -/
theorem Arithmetic.rootn_two_eq_sqrt (f : Format) (mode : RoundingMode) (x : Datum)
    (hzero : ∀ q, x ≠ .finite true 0 q) : rootn f mode x 2 = sqrt f mode x := by
  cases x with
  | nan _ _ _ => rfl
  | infinity s => cases s <;> rfl
  | finite s c q => cases s <;> cases c <;> first | rfl | exact (hzero q rfl).elim

/-- Every square root, including NaN, invalid, signed-zero and infinite results, is a valid datum of
the format. -/
theorem Arithmetic.sqrt_valid (f : Format) (mode : RoundingMode) (x : Datum) :
    (sqrt f mode x).value.Valid f := by
  by_cases hz : ∃ q, x = .finite true 0 q
  · obtain ⟨q, rfl⟩ := hz
    exact projectMagnitude_valid f mode true (by rfl) _
  · rw [← rootn_two_eq_sqrt f mode x (fun q heq => hz ⟨q, heq⟩)]
    exact rootn_valid f mode x 2

/-- The square-root rounder raises overflow if and only if the rounded quantum exceeds the format's
largest quantum. -/
theorem sqrtMagnitude_overflow_iff (f : Format) (mode : RoundingMode)
    (x : ℚ) (preferred : Int) :
    (sqrtMagnitude f mode x preferred).status.overflow = true ↔
      f.maxQuantum < (sqrtPair f mode x).2 :=
  rootMagnitude_overflow_iff f mode false 2 x preferred

/-- Without overflow, the quantum of the rounded square root is at most the format's largest
quantum. -/
theorem sqrtMagnitude_quantum_le_of_no_overflow (f : Format) (mode : RoundingMode)
    (x : ℚ) (preferred : Int)
    (hfinite : (sqrtMagnitude f mode x preferred).status.overflow = false) :
    (sqrtPair f mode x).2 ≤ f.maxQuantum :=
  rootMagnitude_quantum_le_of_no_overflow f mode false 2 x preferred hfinite

/-- Without overflow, the delivered square root is finite and has the value of the grid-rounded
root, whichever cohort member is selected. -/
theorem sqrtMagnitude_value (f : Format) (mode : RoundingMode)
    (x : ℚ) (preferred : Int) (hq : (sqrtPair f mode x).2 ≤ f.maxQuantum) :
    (sqrtMagnitude f mode x preferred).value.toRat? =
      some ((mode.sqrtRound (x / (10 : ℚ) ^ (2 * sqrtQuantum f x)) : ℚ) *
        (10 : ℚ) ^ sqrtQuantum f x) := by
  simpa only [sqrtMagnitude, RoundingMode.sqrtRound, sqrtQuantum, Nat.cast_ofNat,
    Bool.false_eq_true, ↓reduceIte, one_mul] using rootMagnitude_value f mode false 2 x preferred hq

/-- Scaling by a decimal quantum commutes with the nonnegative mathematical square root. -/
theorem sqrt_scaled (x : ℚ) (q : Int) :
    Real.sqrt ((x / (10 : ℚ) ^ (2 * q) : ℚ) : ℝ) * (10 : ℝ) ^ q =
      Real.sqrt (x : ℝ) := by
  have hu : 0 < (10 : ℝ) ^ q := zpow_pos (by norm_num) _
  have he : (10 : ℝ) ^ (2 * q) = ((10 : ℝ) ^ q) ^ 2 := by
    rw [mul_comm 2 q, zpow_mul]
    norm_num
  rw [Rat.cast_div, Rat.cast_zpow, Rat.cast_ofNat, he,
    Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hu.le, div_mul_cancel₀ _ hu.ne']

/-- An overflowing square root of a nonnegative rational has an exact root strictly above the
greatest finite magnitude. -/
theorem maxFinite_lt_sqrt_of_overflow (f : Format) (mode : RoundingMode) {x : ℚ} (hx : 0 ≤ x)
    (h : f.maxQuantum < (sqrtPair f mode x).2) :
    ((f.coefficientBound - 1 : Nat) : ℝ) * (10 : ℝ) ^ f.maxQuantum < Real.sqrt (x : ℝ) := by
  simpa only [realRoot_two] using
    maxFinite_lt_realRoot_of_overflow f mode false (degree := 2) (by decide) hx h

/-- Without overflow, the delivered square root is finite, and its error is the error of the integer
square-root rounding at the scaled radicand, times the grid unit. -/
theorem sqrtMagnitude_value_sub_sqrt (f : Format) (mode : RoundingMode) (x : ℚ)
    (preferred : Int)
    (hfinite : (sqrtMagnitude f mode x preferred).status.overflow = false) :
    ∃ value : ℚ, (sqrtMagnitude f mode x preferred).value.toRat? = some value ∧
      (value : ℝ) - Real.sqrt (x : ℝ) =
        ((mode.sqrtRound (x / (10 : ℚ) ^ (2 * sqrtQuantum f x)) : ℝ) -
          Real.sqrt ((x / (10 : ℚ) ^ (2 * sqrtQuantum f x) : ℚ) : ℝ)) *
            (10 : ℝ) ^ sqrtQuantum f x := by
  have hq := sqrtMagnitude_quantum_le_of_no_overflow f mode x preferred hfinite
  refine ⟨_, sqrtMagnitude_value f mode x preferred hq, ?_⟩
  simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat]
  rw [sub_mul, sqrt_scaled]

/-- The actual returned datum is within half a grid unit of the mathematical root. -/
theorem sqrtMagnitude_error_le_half (f : Format) (mode : RoundingMode)
    (hm : mode = .nearest ∨ mode = .nearestAway)
    {x : ℚ} (hx : 0 ≤ x) (preferred : Int)
    (hfinite : (sqrtMagnitude f mode x preferred).status.overflow = false) :
    ∃ value : ℚ, (sqrtMagnitude f mode x preferred).value.toRat? = some value ∧
      |(value : ℝ) - Real.sqrt (x : ℝ)| ≤ (10 : ℝ) ^ sqrtQuantum f x / 2 := by
  simpa only [sqrtMagnitude, sqrtQuantum, Bool.false_eq_true, ↓reduceIte, one_mul, realRoot_two]
    using rootMagnitude_error_le_half f mode false hm (degree := 2) (by decide) hx preferred hfinite

/-- Squared equality tests real numerical exactness, including irrational roots. -/
theorem sqrtMagnitude_inexact_iff (f : Format) (mode : RoundingMode)
    {x : ℚ} (hx : 0 ≤ x) (value : ℚ) (preferred : Int)
    (hq : (sqrtPair f mode x).2 ≤ f.maxQuantum)
    (hv : (sqrtMagnitude f mode x preferred).value.toRat? = some value) :
    (sqrtMagnitude f mode x preferred).status.inexact = true ↔
      (value : ℝ) ≠ Real.sqrt (x : ℝ) := by
  have hfinite := Bool.eq_false_iff.mpr (fun h =>
    (not_lt.mpr hq) ((sqrtMagnitude_overflow_iff f mode x preferred).mp h))
  simpa only [sqrtMagnitude, Bool.false_eq_true, ↓reduceIte, one_mul, realRoot_two] using
    rootMagnitude_inexact_iff f mode false (degree := 2) (by decide) hx value preferred hfinite hv

end FloatLib.Floats.Formats.DecimalInterchange
