/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/
module

public import FloatLib.Floats.Formats.DecimalInterchange.Algebraic.Root.Exact
public import FloatLib.Floats.Formats.DecimalInterchange.Cohort.Optimal -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.DecimalInterchange.Sqrt.Proof -- shake: keep (public reexport)

/-!
# Exact representable square roots

If the root is representable, it has an integer coefficient on a fine enough decimal grid, and
squaring that integer gives back the scaled radicand. So every rounding mode recovers the same
root, the root of `2.25` is `1.5` in all five modes, and nothing ever has to test for
irrationality.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange

/-- Refining a root's decimal grid produces an exact integer square after scaling. -/
theorem scaled_decimal_sq (c : Nat) {q r : Int} (hqr : r ≤ q) :
    ((c : ℚ) * (10 : ℚ) ^ q) ^ 2 / (10 : ℚ) ^ (2 * r) =
      (((c * 10 ^ (q - r).toNat : Nat) : ℚ)) ^ 2 :=
  scaled_decimal_pow 2 c hqr

/-- Recovering a representable root on any finer grid preserves its exact value. -/
theorem RoundingMode.sqrtRound_exact_value (mode : RoundingMode) (c : Nat)
    {q r : Int} (hqr : r ≤ q) :
    (mode.sqrtRound (((c : ℚ) * (10 : ℚ) ^ q) ^ 2 / (10 : ℚ) ^ (2 * r)) : ℚ) *
        (10 : ℚ) ^ r = (c : ℚ) * (10 : ℚ) ^ q :=
  mode.rootRound_exact_value false (degree := 2) (by decide) c hqr

/-- The coefficient of an exact representable root cannot require a carry. -/
theorem sqrtRound_lt_coefficientBound_of_valid (f : Format) (mode : RoundingMode)
    (s : Bool) (c : Nat) (q : Int) (hvalid : (Datum.finite s c q).Valid f) :
    mode.sqrtRound (((c : ℚ) * (10 : ℚ) ^ q) ^ 2 /
      (10 : ℚ) ^ (2 * sqrtQuantum f (((c : ℚ) * (10 : ℚ) ^ q) ^ 2))) <
      f.coefficientBound :=
  rootRound_lt_coefficientBound_of_valid f mode false (degree := 2) (by decide) hvalid

/-- An exact root's normalized grid is no coarser than any valid representation of that root. -/
theorem sqrtPair_quantum_le_of_valid (f : Format) (mode : RoundingMode)
    (s : Bool) (c : Nat) (q : Int) (hvalid : (Datum.finite s c q).Valid f) :
    (sqrtPair f mode (((c : ℚ) * (10 : ℚ) ^ q) ^ 2)).2 ≤ q :=
  rootPair_quantum_le_of_valid f mode false (degree := 2) (by decide) hvalid

/-- All five modes recover every representable nonnegative root unchanged. -/
theorem sqrtPair_exact_value (f : Format) (mode : RoundingMode)
    (s : Bool) (c : Nat) (q : Int) (hvalid : (Datum.finite s c q).Valid f) :
    ((sqrtPair f mode (((c : ℚ) * (10 : ℚ) ^ q) ^ 2)).1 : ℚ) *
        (10 : ℚ) ^ (sqrtPair f mode (((c : ℚ) * (10 : ℚ) ^ q) ^ 2)).2 =
      (c : ℚ) * (10 : ℚ) ^ q :=
  rootPair_exact_value f mode false (degree := 2) (by decide) hvalid

/-- Exact representable roots raise none of the five default exception flags. -/
theorem sqrtMagnitude_exact_status (f : Format) (mode : RoundingMode)
    (s : Bool) (c : Nat) (q preferred : Int) (hvalid : (Datum.finite s c q).Valid f) :
    (sqrtMagnitude f mode (((c : ℚ) * (10 : ℚ) ^ q) ^ 2) preferred).status = {} :=
  rootMagnitude_exact_status f mode false (degree := 2) (by decide) preferred hvalid

/-- Exact square-root projection returns the nonnegative root, regardless of its representation. -/
theorem sqrtMagnitude_exact (f : Format) (mode : RoundingMode)
    (s : Bool) (c : Nat) (q preferred : Int) (hvalid : (Datum.finite s c q).Valid f) :
    (sqrtMagnitude f mode (((c : ℚ) * (10 : ℚ) ^ q) ^ 2) preferred).value.toRat? =
      some ((c : ℚ) * (10 : ℚ) ^ q) := by
  simpa only [sqrtMagnitude, Bool.false_eq_true, ↓reduceIte, one_mul] using
    rootMagnitude_exact f mode false (degree := 2) (by decide) preferred hvalid

end FloatLib.Floats.Formats.DecimalInterchange
