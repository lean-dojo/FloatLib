/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/
module

public import FloatLib.Floats.Formats.DecimalInterchange.Sqrt.Runtime
public import FloatLib.Floats.Formats.DecimalInterchange.Algebraic.Root.GridProof

/-!
# Correct rounding of the square-root coefficient

Correct rounding of a square root comes down to integers here. The integer square root brackets
the real square root, and exact squared comparisons then give at most half a unit of error in
either nearest mode and the right one-sided bound in each of the three directed modes.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange

/-- The square of the integer square-root floor does not exceed the nonnegative rational radicand.
-/
theorem sqrtFloor_sq_le {x : ℚ} (hx : 0 ≤ x) : (sqrtFloor x : ℚ) ^ 2 ≤ x :=
  rootFloor_pow_le (degree := 2) (by decide) hx

/-- The square of the successor of the integer square-root floor exceeds the rational radicand. -/
theorem lt_sqrtFloor_succ_sq (x : ℚ) :
    x < ((sqrtFloor x : ℚ) + 1) ^ 2 :=
  lt_rootFloor_succ_pow (degree := 2) (by decide) x

/-- The integer square-root floor is a lower bound on the real square root of a nonnegative
rational. -/
theorem sqrtFloor_le_sqrt {x : ℚ} (hx : 0 ≤ x) :
    (sqrtFloor x : ℝ) ≤ Real.sqrt (x : ℝ) := by
  rw [← realRoot_two]
  exact rootFloor_le_realRoot (degree := 2) (by decide) hx

/-- The real square root of a nonnegative rational is strictly below the successor of its integer
square-root floor. -/
theorem sqrt_lt_sqrtFloor_succ {x : ℚ} (hx : 0 ≤ x) :
    Real.sqrt (x : ℝ) < (sqrtFloor x : ℝ) + 1 := by
  rw [← realRoot_two]
  exact realRoot_lt_rootFloor_succ (degree := 2) (by decide) hx

/-- Square-root rounding picks one of the two integers bracketing the root: the integer square-root
floor or its successor. -/
theorem RoundingMode.sqrtRound_eq_floor_or_succ (mode : RoundingMode) (x : ℚ) :
    mode.sqrtRound x = sqrtFloor x ∨ mode.sqrtRound x = sqrtFloor x + 1 :=
  mode.rootRound_eq_floor_or_succ false 2 x

/-- Square-root rounding never exceeds the successor of the integer square-root floor. -/
theorem RoundingMode.sqrtRound_le_floor_add_one (mode : RoundingMode) (x : ℚ) :
    mode.sqrtRound x ≤ sqrtFloor x + 1 :=
  mode.rootRound_le_floor_add_one false 2 x

/-- Integer squares yield their exact nonnegative roots in all five rounding modes. -/
theorem RoundingMode.sqrtRound_nat_sq (mode : RoundingMode) (n : Nat) :
    mode.sqrtRound ((n : ℚ) ^ 2) = n :=
  mode.rootRound_nat_pow false (degree := 2) (by decide) n

/-- The square of an exact half-integer lies between the same two integer squares. -/
theorem sqrtFloor_midpoint_sq (n : Nat) :
    sqrtFloor (((n : ℚ) + 1 / 2) ^ 2) = n :=
  rootFloor_midpoint_pow (degree := 2) (by decide) n

/-- A tie, a radicand equal to the square of a midpoint `n + 1/2`, rounds to the even neighbor under
nearest-even. -/
theorem sqrtRound_nearest_midpoint (n : Nat) :
    RoundingMode.nearest.sqrtRound (((n : ℚ) + 1 / 2) ^ 2) =
      if n % 2 = 1 then n + 1 else n :=
  rootRound_nearest_midpoint false (degree := 2) (by decide) n

/-- A tie, a radicand equal to the square of a midpoint `n + 1/2`, rounds up to `n + 1` under
nearest-away. -/
theorem sqrtRound_nearestAway_midpoint (n : Nat) :
    RoundingMode.nearestAway.sqrtRound (((n : ℚ) + 1 / 2) ^ 2) = n + 1 :=
  rootRound_nearestAway_midpoint false (degree := 2) (by decide) n

/-- All five modes return a root less than one integer grid unit from the exact root. -/
theorem sqrtRound_error_lt_one (mode : RoundingMode) {x : ℚ} (hx : 0 ≤ x) :
    |(mode.sqrtRound x : ℝ) - Real.sqrt (x : ℝ)| < 1 := by
  rw [← realRoot_two]
  exact rootRound_error_lt_one mode false (degree := 2) (by decide) hx

/-- The exact square test determines which side of the real midpoint contains the root. -/
theorem sqrtRound_error_le_half (mode : RoundingMode)
    (hm : mode = .nearest ∨ mode = .nearestAway) {x : ℚ} (hx : 0 ≤ x) :
    |(mode.sqrtRound x : ℝ) - Real.sqrt (x : ℝ)| ≤ 1 / 2 := by
  rw [← realRoot_two]
  exact rootRound_error_le_half mode false hm (degree := 2) (by decide) hx

/-- Rounding toward zero truncates: the rounded integer square root never exceeds the real square
root. -/
theorem sqrtRound_towardZero_le {x : ℚ} (hx : 0 ≤ x) :
    (RoundingMode.towardZero.sqrtRound x : ℝ) ≤ Real.sqrt (x : ℝ) :=
  sqrtFloor_le_sqrt hx

/-- Rounding toward negative also truncates, since a square root is nonnegative. -/
theorem sqrtRound_down_le {x : ℚ} (hx : 0 ≤ x) :
    (RoundingMode.down.sqrtRound x : ℝ) ≤ Real.sqrt (x : ℝ) :=
  sqrtFloor_le_sqrt hx

/-- Rounding toward positive gives an integer at least the real square root. -/
theorem le_sqrtRound_up {x : ℚ} (hx : 0 ≤ x) :
    Real.sqrt (x : ℝ) ≤ (RoundingMode.up.sqrtRound x : ℝ) := by
  rw [← realRoot_two]
  exact le_rootRound_directed_up false (degree := 2) (by decide) hx

end FloatLib.Floats.Formats.DecimalInterchange
