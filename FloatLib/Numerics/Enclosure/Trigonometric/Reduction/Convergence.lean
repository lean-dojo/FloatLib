/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Trigonometric.Convergence -- shake: keep (public reexport)
public import FloatLib.Numerics.Enclosure.Trigonometric.Reduction.Proof

import FloatLib.Numerics.Enclosure.Rational.Hull

/-!
# Convergence with rational period reduction

Nothing forces the integer quotient to settle down. Its magnitude has a bound that depends on the
input, though, so the vanishing quarter-period uncertainty makes the reduction error tend to zero
anyway. Meanwhile the Taylor radius is uniformly bounded by `4^(n+1)/(n+1)!`, and together these
estimates prove endpoint convergence for the executable reduced kernels at every rational input.
-/

public section

namespace FloatLib.Numerics.Enclosure

open Filter
open scoped Topology

/-- Rounding and clamping the approximate quarter period preserve its limit: the rounding moves
it by at most `2 ^ -trigQuarterBits n`, which vanishes. -/
theorem tendsto_trigQuarter :
    Tendsto (fun n : Nat => (trigQuarter n : ℝ)) atTop (𝓝 (Real.pi / 4)) := by
  have hlo : (1 / 2 : ℝ) ≤ Real.pi / 4 :=
    (le_div_iff₀ (by norm_num)).2 (by norm_num; exact Real.two_le_pi)
  have hhi : Real.pi / 4 ≤ 1 := (div_le_one (by norm_num)).2 Real.pi_le_four
  have hbits : Tendsto trigQuarterBits atTop atTop :=
    tendsto_atTop_mono (fun n => (by unfold trigQuarterBits; omega : n ≤ trigQuarterBits n))
      tendsto_id
  have hpow : Tendsto (fun n : Nat => (1 : ℝ) / 2 ^ trigQuarterBits n) atTop (𝓝 0) :=
    (tendsto_const_div_two_pow 1).comp hbits
  have hle : ∀ n : Nat, ((piQuarter n).lo : ℝ) - 1 / 2 ^ trigQuarterBits n ≤
      ((Interval.dyadicDown (trigQuarterBits n) (piQuarter n).lo : ℚ) : ℝ) := fun n => by
    have h := Rat.cast_le (K := ℝ).mpr
      (Interval.sub_le_dyadicDown (trigQuarterBits n) (piQuarter n).lo)
    push_cast at h
    exact h
  have hdown : Tendsto (fun n : Nat =>
      ((Interval.dyadicDown (trigQuarterBits n) (piQuarter n).lo : ℚ) : ℝ)) atTop
      (𝓝 (Real.pi / 4)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_piQuarter_lo.sub hpow)
      tendsto_piQuarter_lo hle (fun n => Rat.cast_le.mpr (Interval.dyadicDown_le _ _))
  have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).max
    ((tendsto_const_nhds (x := (1 : ℝ))).min hdown)
  rw [min_eq_right hhi, max_eq_right hlo] at h
  simpa only [trigQuarter, Rat.cast_max, Rat.cast_min, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat] using h

/-- The gap between the upper pi-quarter bound and the clamped quarter period vanishes. -/
theorem tendsto_piQuarter_hi_sub_trigQuarter :
    Tendsto (fun n : Nat => ((piQuarter n).hi : ℝ) - (trigQuarter n : ℝ)) atTop (𝓝 0) := by
  simpa using tendsto_piQuarter_hi.sub tendsto_trigQuarter

/-- The accumulated period error tends to zero without requiring quotient stability. -/
theorem tendsto_trigReductionError (x : ℚ) :
    Tendsto (fun n : Nat => (trigReductionError x n : ℝ)) atTop (𝓝 0) := by
  have hbound := (tendsto_piQuarter_hi_sub_trigQuarter.comp
    (tendsto_add_atTop_nat (Nat.log2 (x.num.natAbs / x.den) / 4))).const_mul
      (8 * (|(x : ℝ)| + 1))
  apply squeeze_zero (fun n => by exact_mod_cast trigReductionError_nonneg x n)
    (fun n => ?_)
    (by simpa using hbound)
  exact_mod_cast trigReductionError_le x n

/-- The bounded reduced arguments give a uniform factorial majorant for the Taylor error. -/
theorem trigRadius_reduced_le (x : ℚ) (degree : Nat) :
    trigRadius (trigReducedArgument x degree) degree ≤ trigRadius 4 degree :=
  trigRadius_le_trigRadius_four (abs_trigReducedArgument_le x degree) degree

/-- The reduced Taylor error tends to zero even though its rational argument varies. -/
theorem tendsto_trigRadius_reduced (x : ℚ) :
    Tendsto (fun n : Nat => (trigRadius (trigReducedArgument x n) n : ℝ))
      atTop (𝓝 0) :=
  tendsto_trigRadius_of_abs_le_four (abs_trigReducedArgument_le x)

/-- The complete radius of the reduced enclosure tends to zero. -/
theorem tendsto_trigReducedRadius (x : ℚ) :
    Tendsto (fun n : Nat => (trigReducedRadius x n : ℝ)) atTop (𝓝 0) := by
  simpa [trigReducedRadius] using
    (tendsto_trigRadius_reduced x).add (tendsto_trigReductionError x)

/-- Reduced sine polynomials converge to the sine of the original argument. -/
theorem tendsto_sinReducedTaylor (x : ℚ) :
    Tendsto (fun n : Nat => (sinTaylor (trigReducedArgument x n) n : ℝ)) atTop
      (𝓝 (Real.sin (x : ℝ))) :=
  RationalInterval.tendsto_of_abs_sub_le (abs_sin_sub_reducedTaylor_le x)
    (tendsto_trigReducedRadius x)

/-- Reduced cosine polynomials converge to the cosine of the original argument. -/
theorem tendsto_cosReducedTaylor (x : ℚ) :
    Tendsto (fun n : Nat => (cosTaylor (trigReducedArgument x n) n : ℝ)) atTop
      (𝓝 (Real.cos (x : ℝ))) :=
  RationalInterval.tendsto_of_abs_sub_le (abs_cos_sub_reducedTaylor_le x)
    (tendsto_trigReducedRadius x)

/-- The reduced sine lower endpoints converge at every rational input. -/
theorem tendsto_sinReduced_lo (x : ℚ) :
    Tendsto (fun n : Nat => ((sinReduced x n).lo : ℝ)) atTop
      (𝓝 (Real.sin (x : ℝ))) :=
  tendsto_restrictUnit_around_lo (tendsto_sinReducedTaylor x) (tendsto_trigReducedRadius x)
    (Real.abs_sin_le_one _)

/-- The reduced sine upper endpoints converge at every rational input. -/
theorem tendsto_sinReduced_hi (x : ℚ) :
    Tendsto (fun n : Nat => ((sinReduced x n).hi : ℝ)) atTop
      (𝓝 (Real.sin (x : ℝ))) :=
  tendsto_restrictUnit_around_hi (tendsto_sinReducedTaylor x) (tendsto_trigReducedRadius x)
    (Real.abs_sin_le_one _)

/-- The reduced cosine lower endpoints converge at every rational input. -/
theorem tendsto_cosReduced_lo (x : ℚ) :
    Tendsto (fun n : Nat => ((cosReduced x n).lo : ℝ)) atTop
      (𝓝 (Real.cos (x : ℝ))) :=
  tendsto_restrictUnit_around_lo (tendsto_cosReducedTaylor x) (tendsto_trigReducedRadius x)
    (Real.abs_cos_le_one _)

/-- The reduced cosine upper endpoints converge at every rational input. -/
theorem tendsto_cosReduced_hi (x : ℚ) :
    Tendsto (fun n : Nat => ((cosReduced x n).hi : ℝ)) atTop
      (𝓝 (Real.cos (x : ℝ))) :=
  tendsto_restrictUnit_around_hi (tendsto_cosReducedTaylor x) (tendsto_trigReducedRadius x)
    (Real.abs_cos_le_one _)

end FloatLib.Numerics.Enclosure
