/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Quantization.Deterministic.Rational

/-!
# Nearest-even rational rounding: order and magnitude

Kernel-checked values of `roundRatEven` at ties of both signs, and its order facts in the forms
a program uses them, each as one application of the library's theorem: the floor and ceiling
bounds, monotonicity, the even candidate at half a unit, the spread of two rounded values and the
magnitude bound.
-/

@[expose] public section

namespace FloatLibTests.Conformance.Numerics.RationalRounding

open FloatLib.Numerics

/-! ## Values -/

-- Ties go to the even neighbour, for either sign, and zero is fixed.
example : roundRatEven (5 / 2) = 2 := by decide +kernel
example : roundRatEven (7 / 2) = 4 := by decide +kernel
example : roundRatEven (-5 / 2) = -2 := by decide +kernel
example : roundRatEven (-7 / 2) = -4 := by decide +kernel
example : roundRatEven (1 / 2) = 0 := by decide +kernel
example : roundRatEven (-1 / 2) = 0 := by decide +kernel
example : roundRatEven 0 = 0 := roundRatEven_zero

-- Away from a tie the nearer integer wins.
example : roundRatEven (12 / 5) = 2 := by decide +kernel
example : roundRatEven (13 / 5) = 3 := by decide +kernel
example : roundRatEven (-13 / 5) = -3 := by decide +kernel

-- The odd neighbour of a tie is not the result, so the evenness premise of
-- `roundRatEven_eq_of_error_le_half` cannot be dropped: `|3 - 5 / 2| = 1 / 2` and the result is 2.
example : |((3 : ℤ) : ℚ) - 5 / 2| ≤ 1 / 2 ∧ roundRatEven (5 / 2) ≠ 3 := by
  refine ⟨by norm_num, by decide +kernel⟩

/-! ## The order facts as a program uses them -/

/-- The rounding is at least the floor. -/
example (q : ℚ) : ⌊q⌋ ≤ roundRatEven q := floor_le_roundRatEven q

/-- The rounding is at most the floor plus one. -/
example (q : ℚ) : roundRatEven q ≤ ⌊q⌋ + 1 :=
  (roundRatEven_le_ceil q).trans (Int.ceil_le_floor_add_one q)

/-- The rounding is monotone. -/
example {q q' : ℚ} (h : q ≤ q') : roundRatEven q ≤ roundRatEven q' := roundRatEven_mono h

/-- A value within one half of zero rounds to zero. -/
example {q : ℚ} (h : |q| ≤ 1 / 2) : roundRatEven q = 0 :=
  roundRatEven_eq_of_error_le_half q 0 (by simpa using h) rfl

/-- A value in `(1 / 2, 1]` rounds to one. -/
example {q : ℚ} (h₁ : 1 / 2 < q) (h₂ : q ≤ 1) : roundRatEven q = 1 :=
  roundRatEven_eq_of_error_lt_half q 1 (by rw [abs_lt]; constructor <;> push_cast <;> linarith)

/-- Two rounded values are at most one further apart than their inputs. -/
example (q q' : ℚ) : (roundRatEven q' : ℚ) - roundRatEven q ≤ q' - q + 1 :=
  roundRatEven_sub_le q q'

/-- The magnitude grows by at most one half. -/
example (q : ℚ) : |(roundRatEven q : ℚ)| ≤ |q| + 1 / 2 := abs_roundRatEven_le q

end FloatLibTests.Conformance.Numerics.RationalRounding
