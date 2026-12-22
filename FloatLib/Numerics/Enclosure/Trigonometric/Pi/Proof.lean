/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Trigonometric.Pi.Runtime
public import FloatLib.Numerics.Enclosure.Trigonometric.Reduction.Proof

import FloatLib.Numerics.ErrorBound.Algebra

/-!
# Containment after exact rational angle reduction

Removing a whole number of full turns leaves sine and cosine unchanged. Their global Lipschitz
bounds control the uncertainty in pi that remains, and for the cosine also the bound
`|cos t - cos a| ≤ |t - a| (|a| + |t - a|)`, which is small near zero. The usual Taylor remainder
then gives a real containment theorem at every degree.
-/

public section

namespace FloatLib.Numerics.Enclosure

/-- Exact angle reduction bounds the remaining pi-scaled angle by one. -/
theorem abs_piReduced_le (argument : ℚ) : |piReduced argument| ≤ 1 := by
  have hlo := Int.floor_le (argument / 2 + 1 / 2)
  have hhi := Int.lt_floor_add_one (argument / 2 + 1 / 2)
  rw [abs_le]
  dsimp [piReduced, piTurns]
  constructor <;> linarith

/-- The Taylor argument is bounded by four independently of the unreduced input. -/
theorem abs_piArgument_le (argument : ℚ) (degree : Nat) :
    |piArgument argument degree| ≤ 4 := by
  have hq := half_le_trigQuarter degree
  have hqhi := trigQuarter_le_one degree
  rw [piArgument, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 4),
    abs_of_nonneg (by linarith : 0 ≤ trigQuarter degree)]
  nlinarith [abs_piReduced_le argument, abs_nonneg (piReduced argument)]

/-- Exact removal of full turns preserves sine. -/
theorem sin_piReduced (argument : ℚ) :
    Real.sin ((piReduced argument : ℚ) * Real.pi) =
      Real.sin ((argument : ℝ) * Real.pi) := by
  have hangle : ((piReduced argument : ℚ) : ℝ) * Real.pi =
      (argument : ℝ) * Real.pi - (piTurns argument : ℝ) * (2 * Real.pi) := by
    push_cast [piReduced]
    ring
  rw [hangle, Real.sin_sub_int_mul_two_pi]

/-- Exact removal of full turns preserves cosine. -/
theorem cos_piReduced (argument : ℚ) :
    Real.cos ((piReduced argument : ℚ) * Real.pi) =
      Real.cos ((argument : ℝ) * Real.pi) := by
  have hangle : ((piReduced argument : ℚ) : ℝ) * Real.pi =
      (argument : ℝ) * Real.pi - (piTurns argument : ℝ) * (2 * Real.pi) := by
    push_cast [piReduced]
    ring
  rw [hangle, Real.cos_sub_int_mul_two_pi]

/-- The rational approximation error bounds distance from the exact reduced angle. -/
theorem abs_piArgument_sub_le (argument : ℚ) (degree : Nat) :
    |(piArgument argument degree : ℝ) - (piReduced argument : ℚ) * Real.pi| ≤
      (piArgumentError argument degree : ℝ) := by
  have hlo := trigQuarter_le_pi_quarter degree
  have hhi := (contains_piQuarter degree).2
  have hid : (piArgument argument degree : ℝ) - (piReduced argument : ℚ) * Real.pi =
      -(4 * (piReduced argument : ℚ) * (Real.pi / 4 - (trigQuarter degree : ℝ))) := by
    push_cast [piArgument]
    ring
  rw [hid, abs_neg, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hlo)]
  push_cast [piArgumentError]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hhi _)
    (mul_nonneg (by norm_num) (abs_nonneg _))

/-- The argument uncertainty transfers through sine by its global Lipschitz bound. -/
theorem abs_sinPi_sub_sinArgument_le (argument : ℚ) (degree : Nat) :
    |Real.sin ((argument : ℝ) * Real.pi) - Real.sin (piArgument argument degree : ℝ)| ≤
      (piArgumentError argument degree : ℝ) := by
  have h := Real.abs_sin_sub_sin_le (piArgument argument degree : ℝ)
    ((piReduced argument : ℚ) * Real.pi)
  rw [sin_piReduced, abs_sub_comm] at h
  exact h.trans (abs_piArgument_sub_le argument degree)

/-- The cosine is flat at zero: its change is at most the change of the argument times the
argument plus that change, in magnitude. -/
theorem abs_cos_sub_cos_le_mul (t a : ℝ) :
    |Real.cos t - Real.cos a| ≤ |t - a| * (|a| + |t - a|) := by
  rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_two]
  have hsum := Real.abs_sin_le_abs (x := (t + a) / 2)
  have hdiff := Real.abs_sin_le_abs (x := (t - a) / 2)
  have hsum' : |(t + a) / 2| ≤ (|a| + |t - a|) := by
    rw [abs_div, abs_two]
    have : |t + a| ≤ 2 * |a| + |t - a| := by
      calc |t + a| = |(t - a) + 2 * a| := by ring_nf
        _ ≤ |t - a| + |2 * a| := abs_add_le _ _
        _ = 2 * |a| + |t - a| := by rw [abs_mul, abs_two]; ring
    linarith [abs_nonneg (t - a)]
  have hdiff' : |(t - a) / 2| = |t - a| / 2 := by rw [abs_div, abs_two]
  calc 2 * |Real.sin ((t + a) / 2)| * |Real.sin ((t - a) / 2)|
      ≤ 2 * (|a| + |t - a|) * (|t - a| / 2) := by
        gcongr
        · exact hsum.trans hsum'
        · exact hdiff.trans hdiff'.le
    _ = |t - a| * (|a| + |t - a|) := by ring

/-- The argument uncertainty transfers through cosine by its global Lipschitz bound, and near zero
by the flatness bound `abs_cos_sub_cos_le_mul`. -/
theorem abs_cosPi_sub_cosArgument_le (argument : ℚ) (degree : Nat) :
    |Real.cos ((argument : ℝ) * Real.pi) - Real.cos (piArgument argument degree : ℝ)| ≤
      (cosPiArgumentError argument degree : ℝ) := by
  have hδ := abs_piArgument_sub_le argument degree
  have hlip := Real.abs_cos_sub_cos_le (piArgument argument degree : ℝ)
    ((piReduced argument : ℚ) * Real.pi)
  rw [cos_piReduced, abs_sub_comm] at hlip
  have hflat := abs_cos_sub_cos_le_mul ((piReduced argument : ℚ) * Real.pi)
    (piArgument argument degree : ℝ)
  rw [cos_piReduced, abs_sub_comm ((piReduced argument : ℚ) * Real.pi)] at hflat
  push_cast [cosPiArgumentError]
  refine le_min (hlip.trans hδ) (hflat.trans ?_)
  exact mul_le_mul hδ (by linarith) (by positivity) ((abs_nonneg _).trans hδ)

/-- Taylor and argument errors together bound the pi-scaled sine polynomial. -/
theorem abs_sinPi_sub_taylor_le (argument : ℚ) (degree : Nat) :
    |Real.sin ((argument : ℝ) * Real.pi) -
      (sinTaylor (piArgument argument degree) degree : ℝ)| ≤ (piRadius argument degree : ℝ) := by
  simpa only [piRadius, Rat.cast_add] using
    compose_error (abs_sinPi_sub_sinArgument_le argument degree)
      (abs_sin_sub_sinTaylor_le (piArgument argument degree) degree)

/-- Taylor and argument errors together bound the pi-scaled cosine polynomial. -/
theorem abs_cosPi_sub_taylor_le (argument : ℚ) (degree : Nat) :
    |Real.cos ((argument : ℝ) * Real.pi) -
      (cosTaylor (piArgument argument degree) degree : ℝ)| ≤
        (cosPiRadius argument degree : ℝ) := by
  simpa only [cosPiRadius, Rat.cast_add] using
    compose_error (abs_cosPi_sub_cosArgument_le argument degree)
      (abs_cos_sub_cosTaylor_le (piArgument argument degree) degree)

/-- Every sine enclosure contains the exact value, including rational-angle special values. -/
theorem contains_sinPi (argument : ℚ) (degree : Nat) :
    (sinPi argument degree).Contains (Real.sin ((argument : ℝ) * Real.pi)) :=
  contains_restrictUnit (RationalInterval.contains_around (abs_sinPi_sub_taylor_le argument degree))
    (Real.abs_sin_le_one _)

/-- Every cosine enclosure contains the exact value. -/
theorem contains_cosPi (argument : ℚ) (degree : Nat) :
    (cosPi argument degree).Contains (Real.cos ((argument : ℝ) * Real.pi)) :=
  contains_restrictUnit (RationalInterval.contains_around (abs_cosPi_sub_taylor_le argument degree))
    (Real.abs_cos_le_one _)

end FloatLib.Numerics.Enclosure
