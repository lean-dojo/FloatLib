/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Exact.RationalPower.Runtime

/-!
# Real correctness of rational-power comparisons

For positive bases the exact equality test is complete, and every interval that the search tries
contains the exact logarithm difference: the logarithm differences by `converges_logDifference`,
and the interval of an exact power `p` because `1 - 1 / u ≤ log u ≤ u - 1` at `u = p / target`
(`exactPower?_spec`, `contains_searchIntervals`). The logarithm is strictly increasing on positive
values, so the sign of that difference is the ordering of the power and the target. A direct
comparison raises both sides to the exponent's denominator, which keeps their order
(`cmp_intPow_pow`). Zero bases, unit bases, and zero exponents are covered by evaluation.
-/

@[expose] public section

namespace FloatLib.Numerics.RationalPower

/-- `intPow` is the integer power. -/
theorem intPow_eq_zpow (base : ℚ) (exponent : ℤ) : intPow base exponent = base ^ exponent := by
  unfold intPow
  split
  · rename_i hnonneg
    conv_rhs => rw [← Int.toNat_of_nonneg hnonneg]
    rw [zpow_natCast]
  · rename_i hnegative
    have hexponent : exponent = -(exponent.natAbs : ℤ) := by omega
    conv_rhs => rw [hexponent]
    rw [zpow_neg, zpow_natCast, inv_pow]

/-- For a positive base and target and an exponent `n / d` in lowest terms, the order of
`base ^ n` and `target ^ d` is the order of the real power `base ^ (n / d)` and the target. -/
theorem cmp_intPow_pow (base exponent target : ℚ) (hbase : 0 < base) (htarget : 0 < target) :
    cmp (intPow base exponent.num) (target ^ exponent.den) =
      cmp ((base : ℝ) ^ (exponent : ℝ)) (target : ℝ) := by
  have hbaseReal : 0 < (base : ℝ) := by exact_mod_cast hbase
  have htargetReal : 0 < (target : ℝ) := by exact_mod_cast htarget
  have hden : (exponent.den : ℝ) ≠ 0 := by exact_mod_cast exponent.den_nz
  have hscaled : (exponent : ℝ) * (exponent.den : ℝ) = ((exponent.num : ℤ) : ℝ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ hden]
  have hpower : ((base : ℝ) ^ (exponent : ℝ)) ^ exponent.den = (base : ℝ) ^ exponent.num := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbaseReal.le, hscaled, Real.rpow_intCast]
  have hpositive := Real.rpow_pos_of_pos hbaseReal (exponent : ℝ)
  rw [← (Rat.cast_strictMono (K := ℝ)).cmp_map_eq, intPow_eq_zpow,
    Rat.cast_zpow, Rat.cast_pow, ← hpower]
  simp only [cmp, cmpUsing,
    pow_lt_pow_iff_left₀ hpositive.le htargetReal.le exponent.den_nz,
    pow_lt_pow_iff_left₀ htargetReal.le hpositive.le exponent.den_nz]

/-- An exact power that `exactPower?` gives is the real power. -/
theorem exactPower?_spec {base exponent target power : ℚ} (hbase : 0 < base)
    (h : exactPower? base exponent target = some power) :
    (power : ℝ) = (base : ℝ) ^ (exponent : ℝ) := by
  have hspec := exactRoot?_spec base exponent hbase
  unfold exactPower? at h
  split at h
  · rename_i exact hexact
    rw [hexact] at hspec
    change (base : ℝ) ^ (exponent : ℝ) = (exact.root : ℝ) ^ exact.numerator at hspec
    split at h
    · rw [← Option.some.inj h, hspec, ← Rat.cast_zpow, ExactRoot.zpow_eq_powerBase_pow]
    · simp at h
  · simp at h

/-- Every interval of `searchIntervals` contains the exact logarithm difference. -/
theorem contains_searchIntervals (base exponent target : ℚ) (hbase : 0 < base)
    (htarget : 0 < target) (level : Nat) :
    (searchIntervals base exponent target level).Contains
      (Real.log ((base : ℝ) ^ (exponent : ℝ)) - Real.log (target : ℝ)) := by
  have hdifference := converges_logDifference
    (min (Enclosure.Comparison.startBits exponent) (Enclosure.Comparison.startBits target))
    base exponent target hbase htarget
  dsimp only [searchIntervals]
  refine (hdifference.prefixed fun level _ => ?_).contains level
  split
  · split
    · rename_i power hpower
      have hpowerReal := exactPower?_spec hbase hpower
      have hpositive : (0 : ℝ) < power := by
        rw [hpowerReal]
        exact Real.rpow_pos_of_pos (by exact_mod_cast hbase) _
      have htargetReal : (0 : ℝ) < target := by exact_mod_cast htarget
      have hratio : (0 : ℝ) < power / target := div_pos hpositive htargetReal
      change ((1 - target / power : ℚ) : ℝ) ≤ _ ∧ _ ≤ ((power / target - 1 : ℚ) : ℝ)
      rw [← hpowerReal, ← Real.log_div hpositive.ne' htargetReal.ne']
      push_cast
      exact ⟨by simpa [inv_div] using Real.one_sub_inv_le_log_of_pos hratio,
        Real.log_le_sub_one_of_pos hratio⟩
    · exact hdifference.contains _
  · exact hdifference.contains _

/-- For a positive base and target, the search returns the ordering of the real power and the
target. -/
theorem searchCompare_eq_real (base exponent target : ℚ) (hbase : 0 < base)
    (htarget : 0 < target) :
    searchCompare base exponent target hbase htarget =
      cmp ((base : ℝ) ^ (exponent : ℝ)) (target : ℝ) := by
  have hbaseReal : 0 < (base : ℝ) := by exact_mod_cast hbase
  have htargetReal : 0 < (target : ℝ) := by exact_mod_cast htarget
  unfold searchCompare
  split
  · rename_i hequal
    rw [(powEq_iff base exponent target hbase).mp hequal, cmp_self_eq_eq]
  · refine (Enclosure.Comparison.compare_eq_real _ _ _
      (Real.log ((base : ℝ) ^ (exponent : ℝ)) - Real.log (target : ℝ)) fun level => ?_).trans ?_
    · rw [Enclosure.Comparison.cacheIntervals_apply]
      exact contains_searchIntervals base exponent target hbase htarget level
    rw [Rat.cast_zero, cmp_sub_zero]
    simp only [cmp, cmpUsing,
      Real.log_lt_log_iff (Real.rpow_pos_of_pos hbaseReal _) htargetReal,
      Real.log_lt_log_iff htargetReal (Real.rpow_pos_of_pos hbaseReal _)]

/-- For every `base ≥ 0`, `compare` returns the ordering of the real power and the target. At
`base = 0` with a negative exponent the real power is Mathlib's `0 ^ y = 0`, not a pole, so callers
that need the pole handle that case first. -/
theorem compare_eq_real (base exponent target : ℚ) (hbase : 0 ≤ base) :
    compare base exponent target = cmp ((base : ℝ) ^ (exponent : ℝ)) (target : ℝ) := by
  unfold compare
  split
  · rename_i hunit
    have hpower : (base : ℝ) ^ (exponent : ℝ) = ((1 : ℚ) : ℝ) := by
      rcases hunit with rfl | rfl <;> simp
    rw [hpower, ← (Rat.cast_strictMono (K := ℝ)).cmp_map_eq]
  · rename_i hunit
    split
    · rename_i hpositive
      have hbaseReal : 0 < (base : ℝ) := by exact_mod_cast hpositive
      split
      · rename_i htarget
        split
        · exact cmp_intPow_pow base exponent target hpositive htarget
        · exact searchCompare_eq_real base exponent target hpositive htarget
      · rename_i htarget
        have htargetReal : (target : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt htarget
        exact ((cmp_eq_gt_iff _ _).mpr
          (htargetReal.trans_lt (Real.rpow_pos_of_pos hbaseReal _))).symm
    · rename_i hpositive
      have hzero : base = 0 := le_antisymm (le_of_not_gt hpositive) hbase
      have hexponent : (exponent : ℝ) ≠ 0 := by
        exact_mod_cast fun h => hunit (Or.inr h)
      rw [hzero, Rat.cast_zero, Real.zero_rpow hexponent,
        ← (Rat.cast_strictMono (K := ℝ)).cmp_map_eq, Rat.cast_zero]

/-- For a positive base and target, the scaled search returns the ordering of
`base ^ exponent * 2 ^ shift` and the target. -/
theorem searchScaled_eq_real (base exponent shift target : ℚ) (hbase : 0 < base)
    (htarget : 0 < target) :
    searchScaled base exponent shift target hbase htarget =
      cmp ((base : ℝ) ^ (exponent : ℝ) * 2 ^ (shift : ℝ)) (target : ℝ) := by
  have hbaseReal : 0 < (base : ℝ) := by exact_mod_cast hbase
  have htargetReal : 0 < (target : ℝ) := by exact_mod_cast htarget
  have hpower : 0 < (base : ℝ) ^ (exponent : ℝ) * 2 ^ (shift : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos hbaseReal _) (Real.rpow_pos_of_pos two_pos _)
  unfold searchScaled
  split
  · rename_i hequal
    rw [(scaledPowEq_iff base exponent shift target hbase htarget).mp hequal, cmp_self_eq_eq]
  · rw [Enclosure.Comparison.compare_eq_real _ _ _ _
      (fun level => contains_logScaledDifference base exponent shift target (2 ^ level)
        hbase htarget), Rat.cast_zero, cmp_sub_zero]
    simp only [cmp, cmpUsing, Real.log_lt_log_iff hpower htargetReal,
      Real.log_lt_log_iff htargetReal hpower]

/--
For every positive base, `compareScaled` returns the ordering of the real number
`base ^ exponent * 2 ^ shift` and the target.
-/
theorem compareScaled_eq_real (base exponent shift target : ℚ) (hbase : 0 < base) :
    compareScaled base exponent shift target =
      cmp ((base : ℝ) ^ (exponent : ℝ) * 2 ^ (shift : ℝ)) (target : ℝ) := by
  have hbaseReal : 0 < (base : ℝ) := by exact_mod_cast hbase
  have hpower : 0 < (base : ℝ) ^ (exponent : ℝ) * 2 ^ (shift : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos hbaseReal _) (Real.rpow_pos_of_pos two_pos _)
  unfold compareScaled
  simp only [hbase, ↓reduceDIte]
  split
  · rename_i htarget
    split
    · rename_i hshift
      have hinteger : (shift : ℝ) = (shift.num : ℝ) := by
        rw [← Rat.cast_intCast, (Rat.den_eq_one_iff shift).mp hshift.1]
      have htwo : (0 : ℝ) < 2 ^ shift.num := zpow_pos two_pos _
      rw [compare_eq_real base exponent _ hbase.le, hinteger, Real.rpow_intCast,
        ← (strictMono_mul_right_of_pos htwo).cmp_map_eq]
      congr 1
      push_cast
      rw [mul_assoc, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, mul_one]
    · exact searchScaled_eq_real base exponent shift target hbase htarget
  · rename_i htarget
    have htargetReal : (target : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt htarget
    exact ((cmp_eq_gt_iff _ _).mpr (htargetReal.trans_lt hpower)).symm

end FloatLib.Numerics.RationalPower
