/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/
module

public import FloatLib.Floats.Formats.DecimalInterchange.Algebraic.Root.Direction
public import FloatLib.Floats.Formats.DecimalInterchange.Sqrt.Semantics -- shake: keep (public reexport)

/-!
# Directed square-root bounds and tininess

Without overflow, the returned values bound the real square root from the requested side, and the
downward bound holds on overflow too. Decimal underflow tests the exact root, before rounding.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange

/-- Rounding toward positive, a nonoverflowing square root of a nonnegative rational is finite and
at least the real square root. -/
theorem le_sqrtMagnitude_up (f : Format) {x : ℚ} (hx : 0 ≤ x)
    (preferred : Int)
    (hfinite : (sqrtMagnitude f .up x preferred).status.overflow = false) :
    ∃ value : ℚ, (sqrtMagnitude f .up x preferred).value.toRat? = some value ∧
      Real.sqrt (x : ℝ) ≤ (value : ℝ) := by
  simpa only [sqrtMagnitude, Bool.false_eq_true, ↓reduceIte, one_mul, realRoot_two] using
    le_rootMagnitude_up f false (degree := 2) (by decide) hx preferred hfinite

/-- Rounding toward zero or toward negative, a square root of a nonnegative rational is finite and
at most the real square root, and the two modes agree because the root is nonnegative. An overflow
delivers the greatest finite datum, which lies below the root. -/
theorem sqrtMagnitude_directed_le (f : Format) (mode : RoundingMode)
    (hm : mode = .towardZero ∨ mode = .down) {x : ℚ} (hx : 0 ≤ x)
    (preferred : Int) :
    ∃ value : ℚ, (sqrtMagnitude f mode x preferred).value.toRat? = some value ∧
      (value : ℝ) ≤ Real.sqrt (x : ℝ) := by
  obtain ⟨value, hv, hle⟩ :=
    abs_rootMagnitude_towardZero_le f false (degree := 2) (by decide) hx preferred
  rw [realRoot_two] at hle
  rcases hm with rfl | rfl <;> exact ⟨value, hv, (le_abs_self _).trans hle⟩

/-- In every rounding direction, a nonoverflowing square root of a nonnegative rational is finite
and less than one grid unit from the real square root. -/
theorem sqrtMagnitude_error_lt_one (f : Format) (mode : RoundingMode)
    {x : ℚ} (hx : 0 ≤ x) (preferred : Int)
    (hfinite : (sqrtMagnitude f mode x preferred).status.overflow = false) :
    ∃ value : ℚ, (sqrtMagnitude f mode x preferred).value.toRat? = some value ∧
      |(value : ℝ) - Real.sqrt (x : ℝ)| < (10 : ℝ) ^ sqrtQuantum f x := by
  simpa only [sqrtMagnitude, sqrtQuantum, Bool.false_eq_true, ↓reduceIte, one_mul, realRoot_two]
    using rootMagnitude_error_lt_one f mode false (degree := 2) (by decide) hx preferred hfinite

/-- Underflow compares the exact mathematical root with the least normal magnitude, and an
overflowing root is never tiny. -/
theorem sqrtMagnitude_underflow_iff (f : Format) (mode : RoundingMode)
    {x : ℚ} (hx : 0 ≤ x) (preferred : Int) :
    (sqrtMagnitude f mode x preferred).status.underflow = true ↔
      Real.sqrt (x : ℝ) < (f.minNormal : ℝ) ∧
        (sqrtMagnitude f mode x preferred).status.inexact = true := by
  simpa only [sqrtMagnitude, realRoot_two] using
    rootMagnitude_underflow_iff f mode false (degree := 2) (by decide) hx preferred

end FloatLib.Floats.Formats.DecimalInterchange
