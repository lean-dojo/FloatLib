/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Elementary.Image
public import FloatLib.Numerics.SpecialFunctions.LogAddExp

/-!
# Enclosures of the logarithm of a sum of two exponentials

`Enclosure.logAddExp x y` are rational enclosures of `Numerics.logAddExp x y =
log (exp x + exp y)` at rationals `x` and `y`, and they converge to it (`converges_logAddExp`).
They evaluate the shifted form `max x y + log (1 + exp (-|x - y|))`.

`Enclosure.expNeg d` are the enclosures of `exp (-d)` for `d ≥ 0` behind it. At a precision `n`
below `⌊d⌋₊` they are `[0, 2 ^ -n]`, and that step evaluates no exponential.
-/

@[expose] public section

namespace FloatLib.Numerics.Enclosure

open Filter RationalInterval
open scoped Topology

/-- Enclosures of `exp (-d)` for a rational `d ≥ 0`, inside `[0, 1]`: `[0, 2 ^ -n]` at a
precision `n` below `⌊d⌋₊`, and those of `expGrid` from there on. -/
def expNeg (d : ℚ) : ℕ → RationalInterval :=
  prefixed (fun n => ⟨0, 1 / 2 ^ n⟩) ⌊d⌋₊ fun n => (expGrid (-d) n).clamp 0 1

/-- The lower ends of `expNeg` are not negative. -/
theorem expNeg_lo_nonneg (d : ℚ) (n : ℕ) : 0 ≤ (expNeg d n).lo := by
  unfold expNeg prefixed
  split
  · exact le_rfl
  · exact (clamp_bounds 0 1 _).1

/-- The enclosures `expNeg d` converge to `exp (-d)` for `d ≥ 0`. -/
theorem converges_expNeg {d : ℚ} (hd : 0 ≤ d) : Converges (expNeg d) (Real.exp (-(d : ℝ))) := by
  have hreal : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hle : Real.exp (-(d : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hreal)
  have hgrid := converges_expGrid (-d)
  rw [Rat.cast_neg] at hgrid
  refine (hgrid.clamp (lower := 0) (upper := 1) (by simpa using (Real.exp_pos _).le)
    (by simpa using hle)).prefixed fun n hn => ?_
  have hn' : (n : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.le_floor_iff hd).mp hn.le
  have htwo : (2 : ℝ) ^ n ≤ Real.exp (d : ℝ) :=
    calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n
      _ = Real.exp n := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ Real.exp d := Real.exp_le_exp.mpr hn'
  constructor
  · change ((0 : ℚ) : ℝ) ≤ Real.exp (-(d : ℝ))
    rw [Rat.cast_zero]
    exact (Real.exp_pos _).le
  · change Real.exp (-(d : ℝ)) ≤ ((1 / 2 ^ n : ℚ) : ℝ)
    push_cast
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) htwo

/-- Enclosures of `log (exp x + exp y)` at rationals `x` and `y`: `max x y` plus the logarithm,
cut down to `[0, 1]`, of one plus the enclosures of `exp (-|x - y|)`. -/
def logAddExp (x y : ℚ) (n : ℕ) : RationalInterval :=
  (point (max x y)).add ((logInterval ((expNeg |x - y| n).add (point 1)) n).clamp 0 1)

/--
**The enclosures of the logarithm of a sum of two exponentials converge.** At rationals `x` and
`y`, the enclosures `Enclosure.logAddExp x y` contain `Numerics.logAddExp x y`, and their
endpoints tend to it.
-/
theorem converges_logAddExp (x y : ℚ) :
    Converges (logAddExp x y) (Numerics.logAddExp (x : ℝ) (y : ℝ)) := by
  have hcast : ((|x - y| : ℚ) : ℝ) = |(x : ℝ) - (y : ℝ)| := by
    rw [Rat.cast_abs, Rat.cast_sub]
  have hexp := converges_expNeg (abs_nonneg (x - y))
  rw [hcast] at hexp
  have hpos : 0 < Real.exp (-|(x : ℝ) - (y : ℝ)|) := Real.exp_pos _
  have hle : Real.exp (-|(x : ℝ) - (y : ℝ)|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have hsum := hexp.add (Converges.const 1)
  rw [Rat.cast_one] at hsum
  have hlog := hsum.log fun n => by
    have hlo := expNeg_lo_nonneg |x - y| n
    rw [add_def]
    change 0 < (expNeg |x - y| n).lo + 1
    linarith
  have hlower : ((0 : ℚ) : ℝ) ≤ Real.log (Real.exp (-|(x : ℝ) - (y : ℝ)|) + 1) := by
    rw [Rat.cast_zero]
    exact Real.log_nonneg (by linarith)
  have hupper : Real.log (Real.exp (-|(x : ℝ) - (y : ℝ)|) + 1) ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]
    linarith [Real.log_le_sub_one_of_pos
      (show 0 < Real.exp (-|(x : ℝ) - (y : ℝ)|) + 1 by positivity)]
  have h := (Converges.const (max x y)).add (hlog.clamp hlower hupper)
  rw [Rat.cast_max, add_comm (Real.exp _) 1, ← Numerics.logAddExp_eq_max_add] at h
  exact h

end FloatLib.Numerics.Enclosure
