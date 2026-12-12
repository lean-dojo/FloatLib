module

public import FloatLib.Numerics.Exact.RationalRoot.Runtime
public import Mathlib.Data.Rat.Cast.Order

import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Tactic.TypeStar

/-!
# Correctness of rational root comparisons

The ambient ordered field need not contain every root: one nonnegative solution of the power
equation is enough to identify the comparison at every rational boundary.
-/

public section

namespace FloatLib.Numerics

/-- For nonzero degree, compare any rational candidate with a nonnegative root whose power
equals the radicand. The result is the ordering of the root against the candidate. -/
theorem compareRoot_eq_cmp {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (radicand : ℚ) (degree : ℕ) (root : K) (hroot : 0 ≤ root) (hdegree : degree ≠ 0)
    (hpower : root ^ degree = (radicand : K)) (candidate : ℚ) :
    compareRoot radicand degree candidate = cmp root (candidate : K) := by
  by_cases hnegative : candidate < 0
  · have hlt : (candidate : K) < root := lt_of_lt_of_le (by exact_mod_cast hnegative) hroot
    simp only [compareRoot, ite_eq_left hnegative, hlt.cmp_eq_gt]
  · have hc : 0 ≤ (candidate : K) := by exact_mod_cast le_of_not_gt hnegative
    have hcmp : cmp radicand (candidate ^ degree) = cmp root (candidate : K) := by
      rw [← (Rat.cast_strictMono (K := K)).cmp_map_eq, Rat.cast_pow, ← hpower]
      exact (pow_left_strictMonoOn₀ hdegree).cmp_map_eq hroot hc
    by_cases hzero : candidate = 0
    · subst candidate
      simpa [compareRoot, zero_pow hdegree] using hcmp
    · simpa only [compareRoot, ite_eq_right hnegative, ite_eq_right hzero] using hcmp

end FloatLib.Numerics
