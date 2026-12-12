module

public import FloatLib.Numerics.Order.Comparison
public import Mathlib.Basic.Real.Basic

/-!
# Comparing a real target with rational rounding boundaries

Binary and posit rounders both compare a magnitude with rational boundaries. For a negative
target these comparisons can be recovered from the comparator of the original real number.
-/

public section

namespace FloatLib.Numerics

/-- Swapping the answer at the negated rational boundary compares the negated real target. -/
theorem swap_compare_neg_eq_cmp {compare : ℚ → Ordering} {target : ℝ}
    (hcompare : ∀ q : ℚ, compare q = cmp target (q : ℝ)) (q : ℚ) :
    (compare (-q)).swap = cmp (-target) (q : ℝ) :=
  swap_cmp_neg_right hcompare q

end FloatLib.Numerics
