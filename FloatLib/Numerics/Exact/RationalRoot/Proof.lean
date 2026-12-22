module

public import FloatLib.Numerics.Exact.RationalPower.Proof
public import FloatLib.Numerics.Exact.RationalRoot.Runtime
public import Mathlib.Data.Rat.Cast.Order

import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Tactic.TypeStar

/-!
# Correctness of rational root comparisons

The ambient ordered field need not contain every root: one nonnegative solution of the power
equation is enough to identify the comparison at every rational boundary. Both paths of
`compareRoot` return the ordering of the radicand and the candidate's power
(`compareRoot_eq_cmp_pow`): the long one through `RationalPower.compare_eq_real` and the real
root `radicand ^ (1 / degree)`.
-/

public section

namespace FloatLib.Numerics

/-- For a nonnegative radicand, nonzero degree and positive candidate, `compareRoot` is the
ordering of the radicand and the candidate's power, on the short path that forms the power and
on the long path that does not. -/
theorem compareRoot_eq_cmp_pow (radicand : ℚ) (degree : ℕ) (candidate : ℚ)
    (hradicand : 0 ≤ radicand) (hdegree : degree ≠ 0) (hcandidate : 0 < candidate) :
    compareRoot radicand degree candidate = cmp radicand (candidate ^ degree) := by
  unfold compareRoot
  rw [ite_eq_right (not_lt.mpr hcandidate.le), ite_eq_right hcandidate.ne']
  split
  · rfl
  · rw [RationalPower.compare_eq_real radicand _ candidate hradicand]
    have hr : (0 : ℝ) ≤ radicand := by exact_mod_cast hradicand
    have hc : (0 : ℝ) ≤ candidate := by exact_mod_cast hcandidate.le
    have hcast : (((degree : ℚ)⁻¹ : ℚ) : ℝ) = (degree : ℝ)⁻¹ := by push_cast; rfl
    rw [hcast, ← (pow_left_strictMonoOn₀ hdegree).cmp_map_eq (Real.rpow_nonneg hr _) hc,
      Real.rpow_inv_natCast_pow hr hdegree, ← Rat.cast_pow,
      (Rat.cast_strictMono (K := ℝ)).cmp_map_eq]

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
    · have hradicand : 0 ≤ radicand := by
        have h : (0 : K) ≤ radicand := hpower ▸ pow_nonneg hroot degree
        exact_mod_cast h
      rw [compareRoot_eq_cmp_pow radicand degree candidate hradicand hdegree
        (lt_of_le_of_ne (le_of_not_gt hnegative) (Ne.symm hzero)), hcmp]

end FloatLib.Numerics
