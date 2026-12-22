/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Elementary.Termination
public import FloatLib.Numerics.Exact.RationalPower.Enclosure.Runtime
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Containment and refinement of rational-power logarithm bounds

The logarithm ladders contain the exact logarithms and converge to them
(`Enclosure.converges_logLadder`). Scaling and subtraction preserve both properties, so the
logarithm differences converge to the exact one (`converges_logDifference`), and a sequence that
agrees with them from some level on has an interval that excludes zero whenever the power differs
from the target (`exists_logDifference_separating`). The comparison that relies on this decides the
equality case first. The series enclosures of `logScaledDifference` work the same way for the power
times `2 ^ shift`.
-/

@[expose] public section

namespace FloatLib.Numerics.RationalPower

open Filter RationalInterval
open scoped Topology

/-- The logarithm differences converge to the exact difference of real logarithms, at every number
of bits. -/
theorem converges_logDifference (bits : Nat) (base exponent target : ℚ) (hbase : 0 < base)
    (htarget : 0 < target) :
    Converges (logDifference bits base exponent target)
      (Real.log ((base : ℝ) ^ (exponent : ℝ)) - Real.log (target : ℝ)) := by
  have hbaseReal : 0 < (base : ℝ) := by exact_mod_cast hbase
  rw [Real.log_rpow hbaseReal]
  exact ((Enclosure.converges_logLadder bits base hbase).scale exponent).sub
    (Enclosure.converges_logLadder bits target htarget)

/--
When the power differs from the target, a sequence that agrees with the logarithm differences from
the level `count` on has an interval that excludes zero, whatever its first `count` intervals are.
-/
theorem exists_logDifference_separating (bits : Nat) (base exponent target : ℚ)
    (hbase : 0 < base) (htarget : 0 < target)
    (hne : (base : ℝ) ^ (exponent : ℝ) ≠ (target : ℝ)) (first : Nat → RationalInterval)
    (count : Nat) :
    ∃ level, Enclosure.Comparison.Separates
      (prefixed first count (logDifference bits base exponent target) level) 0 := by
  have hbaseReal : 0 < (base : ℝ) := by exact_mod_cast hbase
  have htargetReal : 0 < (target : ℝ) := by exact_mod_cast htarget
  have hdifference :
      Real.log ((base : ℝ) ^ (exponent : ℝ)) - Real.log (target : ℝ) ≠ ((0 : ℚ) : ℝ) := by
    rw [Rat.cast_zero, sub_ne_zero]
    intro hlog
    exact hne (Real.log_injOn_pos (Real.rpow_pos_of_pos hbaseReal _) htargetReal hlog)
  obtain ⟨level, hlevel⟩ :=
    ((converges_logDifference bits base exponent target hbase htarget).comp
      (tendsto_add_atTop_nat count)).exists_separates hdifference
  exact ⟨level + count, by simpa [prefixed] using hlevel⟩

/-- The logarithm of `base ^ exponent * 2 ^ shift`, for a positive base. -/
theorem log_rpow_mul_two_rpow {base : ℚ} (hbase : 0 < base) (exponent shift : ℚ) :
    Real.log ((base : ℝ) ^ (exponent : ℝ) * 2 ^ (shift : ℝ)) =
      (exponent : ℝ) * Real.log (base : ℝ) + (shift : ℝ) * Real.log ((2 : ℚ) : ℝ) := by
  have hbaseReal : 0 < (base : ℝ) := by exact_mod_cast hbase
  rw [Real.log_mul (Real.rpow_pos_of_pos hbaseReal _).ne'
      (Real.rpow_pos_of_pos two_pos _).ne', Real.log_rpow hbaseReal, Real.log_rpow two_pos,
    Rat.cast_ofNat]

/-- The executable interval contains the exact logarithm difference of a scaled power. -/
theorem contains_logScaledDifference (base exponent shift target : ℚ) (degree : Nat)
    (hbase : 0 < base) (htarget : 0 < target) :
    (logScaledDifference base exponent shift target degree).Contains
      (Real.log ((base : ℝ) ^ (exponent : ℝ) * 2 ^ (shift : ℝ)) - Real.log (target : ℝ)) := by
  rw [log_rpow_mul_two_rpow hbase]
  exact contains_sub
    (contains_add (contains_scale (Enclosure.contains_log base degree hbase) exponent)
      (contains_scale (Enclosure.contains_log 2 degree (by norm_num)) shift))
    (Enclosure.contains_log target degree htarget)

/-- Lower endpoints converge to the exact logarithm difference of a scaled power. -/
theorem tendsto_logScaledDifference_lo (base exponent shift target : ℚ)
    (hbase : 0 < base) (htarget : 0 < target) :
    Tendsto (fun degree : Nat => ((logScaledDifference base exponent shift target degree).lo : ℝ))
      atTop
      (𝓝 (Real.log ((base : ℝ) ^ (exponent : ℝ) * 2 ^ (shift : ℝ)) - Real.log (target : ℝ))) := by
  rw [log_rpow_mul_two_rpow hbase]
  exact tendsto_sub_lo
    (tendsto_add_lo
      (tendsto_scale_lo (Enclosure.tendsto_log_lo base hbase)
        (Enclosure.tendsto_log_hi base hbase) exponent)
      (tendsto_scale_lo (Enclosure.tendsto_log_lo 2 (by norm_num))
        (Enclosure.tendsto_log_hi 2 (by norm_num)) shift))
    (Enclosure.tendsto_log_hi target htarget)

/-- Upper endpoints converge to the exact logarithm difference of a scaled power. -/
theorem tendsto_logScaledDifference_hi (base exponent shift target : ℚ)
    (hbase : 0 < base) (htarget : 0 < target) :
    Tendsto (fun degree : Nat => ((logScaledDifference base exponent shift target degree).hi : ℝ))
      atTop
      (𝓝 (Real.log ((base : ℝ) ^ (exponent : ℝ) * 2 ^ (shift : ℝ)) - Real.log (target : ℝ))) := by
  rw [log_rpow_mul_two_rpow hbase]
  exact tendsto_sub_hi
    (tendsto_add_hi
      (tendsto_scale_hi (Enclosure.tendsto_log_lo base hbase)
        (Enclosure.tendsto_log_hi base hbase) exponent)
      (tendsto_scale_hi (Enclosure.tendsto_log_lo 2 (by norm_num))
        (Enclosure.tendsto_log_hi 2 (by norm_num)) shift))
    (Enclosure.tendsto_log_lo target htarget)

/--
When the scaled power differs from the target, doubling the degree eventually gives a logarithm
bound that excludes zero.
-/
theorem exists_logScaledDifference_separating (base exponent shift target : ℚ)
    (hbase : 0 < base) (htarget : 0 < target)
    (hne : (base : ℝ) ^ (exponent : ℝ) * 2 ^ (shift : ℝ) ≠ (target : ℝ)) :
    ∃ level, Enclosure.Comparison.Separates
      (logScaledDifference base exponent shift target (2 ^ level)) 0 := by
  have hbaseReal : 0 < (base : ℝ) := by exact_mod_cast hbase
  have htargetReal : 0 < (target : ℝ) := by exact_mod_cast htarget
  have hdifference :
      Real.log ((base : ℝ) ^ (exponent : ℝ) * 2 ^ (shift : ℝ)) - Real.log (target : ℝ) ≠
        ((0 : ℚ) : ℝ) := by
    rw [Rat.cast_zero, sub_ne_zero]
    intro hlog
    exact hne (Real.log_injOn_pos
      (mul_pos (Real.rpow_pos_of_pos hbaseReal _) (Real.rpow_pos_of_pos two_pos _))
      htargetReal hlog)
  exact Enclosure.Comparison.exists_separating_two_pow 0 hdifference
    (tendsto_logScaledDifference_lo base exponent shift target hbase htarget)
    (tendsto_logScaledDifference_hi base exponent shift target hbase htarget)

end FloatLib.Numerics.RationalPower
