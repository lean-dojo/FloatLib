/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Elementary.Image
public import FloatLib.Numerics.Enclosure.Special.Gamma
public import FloatLib.Numerics.Enclosure.Special.Hypergeometric
public import FloatLib.Numerics.SpecialFunctions.IncompleteGamma

/-!
# Enclosures of the regularized incomplete gamma functions

`Enclosure.igamma a x` and `Enclosure.igammac a x` are rational enclosures of
`Numerics.igamma a x = P (a, x)` and `Numerics.igammac a x = Q (a, x)` at rationals `a > 0` and
`x > 0`, and they converge (`converges_igamma`, `converges_igammac`).

`P (a, x) = exp (a log x - lgamma (a + 1)) * ₁F₁ (a; a + 1; -x)`. The series is one of the series
family (`incompleteGammaSeries`), and the exponential of the exponent, which is itself only
known by enclosures, is their image under `exp` (`RationalInterval.Converges.exp`). The product
is cut to `[0, 1]`, and `Q = 1 - P`.

The series has about `e x` terms and loses about `x / log 2` bits to cancellation, and the
recurrence of `lgamma` takes about `a` steps.
-/

@[expose] public section

namespace FloatLib.Numerics.Enclosure

open Filter RationalInterval
open scoped Topology

/-- The term ratios of the hypergeometric series with `m` upper parameters `a > 0` and `m`
lower parameters `a + 1` are at most `|w| / (k + 1)` in magnitude. -/
theorem abs_hypergeometricRatio_replicate_le {a : ℚ} (ha : 0 < a) (m : ℕ) (w : ℚ) (k : ℕ) :
    |hypergeometricRatio (List.replicate m a) (List.replicate m (a + 1)) w k| ≤
      |w| / ((k : ℚ) + 1) := by
  have hk : (0 : ℚ) < (k : ℚ) + 1 := by positivity
  have hupper : (0 : ℚ) < a + (k : ℚ) := by positivity
  have hlower : (0 : ℚ) < a + 1 + (k : ℚ) := by positivity
  have hpower : (a + (k : ℚ)) ^ m ≤ (a + 1 + (k : ℚ)) ^ m :=
    pow_le_pow_left₀ hupper.le (by linarith) m
  rw [hypergeometricRatio_def]
  simp only [List.map_replicate, List.prod_replicate]
  rw [abs_div, abs_mul, abs_of_pos (pow_pos hupper m),
    abs_of_pos (mul_pos hk (pow_pos hlower m)),
    div_le_div_iff₀ (mul_pos hk (pow_pos hlower m)) hk]
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpower hk.le) (abs_nonneg w)]

/-- The term ratios of `₁F₁ (a; a + 1; w)` at `a > 0` are at most `|w| / (k + 1)` in
magnitude. -/
theorem abs_hypergeometricRatio_succ_le {a : ℚ} (ha : 0 < a) (w : ℚ) (k : ℕ) :
    |hypergeometricRatio [a] [a + 1] w k| ≤ |w| / ((k : ℚ) + 1) :=
  abs_hypergeometricRatio_replicate_le ha 1 w k

/-- The series `₁F₁ (a; a + 1; w) = ∑ w ^ k a / (k ! (a + k))` at `a > 0`, as a series with
rational term ratios, which are at most `1 / 2` from the index `⌈2 |w|⌉` on. -/
def incompleteGammaSeries (a : ℚ) (ha : 0 < a) (w : ℚ) : RatioSeries :=
  RatioSeries.ofFactorialDecay (hypergeometricRatio [a] [a + 1] w) |w|
    (abs_hypergeometricRatio_succ_le ha w)

/-- The enclosures of `incompleteGammaSeries a w` converge to `₁F₁ (a; a + 1; w)`. -/
theorem converges_incompleteGammaSeries {a : ℚ} (ha : 0 < a) (w : ℚ) :
    Converges (incompleteGammaSeries a ha w).enclosure
      (Numerics.hypergeometric [a] [a + 1] w) := by
  refine converges_hypergeometric (by simp) (fun q hq m h => ?_) w rfl
  rw [List.mem_singleton] at hq
  subst hq
  linarith [Nat.cast_nonneg (α := ℚ) m]

/-- Enclosures of the exponent `a log x - lgamma (a + 1)` of the factor of `P (a, x)`. -/
def igammaExponent (a x : ℚ) (n : ℕ) : RationalInterval :=
  ((log x n).scale a).sub (lgamma (a + 1) n)

/-- The enclosures of the exponent converge, for `a > 0` and `x > 0`. -/
theorem converges_igammaExponent {a x : ℚ} (ha : 0 < a) (hx : 0 < x) :
    Converges (igammaExponent a x)
      ((a : ℝ) * Real.log (x : ℝ) - Numerics.lgamma ((a : ℝ) + 1)) := by
  have hpole : ∀ m : ℕ, a + 1 ≠ -(m : ℚ) := fun m h => by
    linarith [Nat.cast_nonneg (α := ℚ) m]
  have h := ((converges_log hx).scale a).sub (converges_lgamma hpole)
  rw [Rat.cast_add, Rat.cast_one] at h
  exact h

/-- Enclosures of `P (a, x)` at rationals `a > 0` and `x > 0`: the image of the exponent under
`exp`, times the series, cut to `[0, 1]`. They are defined at every rational `x`, and they
enclose `P (a, x)` for `x > 0` (`converges_igamma`). -/
def igamma (a x : ℚ) (ha : 0 < a) (n : ℕ) : RationalInterval :=
  ((expImage (igammaExponent a x) n).mul ((incompleteGammaSeries a ha (-x)).enclosure n)).clamp
    0 1

/--
**The enclosures of `P (a, x)` converge.** At rationals `a > 0` and `x > 0`, the enclosures
`Enclosure.igamma a x` contain `Numerics.igamma a x`, and their endpoints tend to it.
-/
theorem converges_igamma {a x : ℚ} (ha : 0 < a) (hx : 0 < x) :
    Converges (igamma a x ha) (Numerics.igamma (a : ℝ) (x : ℝ)) := by
  have hreal : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hxreal : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have h := (converges_igammaExponent ha hx).exp.mul (converges_incompleteGammaSeries ha (-x))
  rw [← Numerics.igamma_eq_exp_mul ha hx] at h
  exact h.clamp (by simpa using Numerics.igamma_nonneg hreal hxreal.le)
    (by simpa using (Numerics.igamma_lt_one hreal hxreal.le).le)

/-- Enclosures of `Q (a, x) = 1 - P (a, x)` at rationals `a > 0` and `x > 0`, cut to
`[0, 1]`. -/
def igammac (a x : ℚ) (ha : 0 < a) (n : ℕ) : RationalInterval :=
  ((point 1).sub (igamma a x ha n)).clamp 0 1

/--
**The enclosures of `Q (a, x)` converge.** At rationals `a > 0` and `x > 0`, the enclosures
`Enclosure.igammac a x` contain `Numerics.igammac a x`, and their endpoints tend to it.
-/
theorem converges_igammac {a x : ℚ} (ha : 0 < a) (hx : 0 < x) :
    Converges (igammac a x ha) (Numerics.igammac (a : ℝ) (x : ℝ)) := by
  have hreal : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hxreal : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have h := (Converges.const 1).sub (converges_igamma ha hx)
  have hvalue : ((1 : ℚ) : ℝ) - Numerics.igamma (a : ℝ) (x : ℝ) =
      Numerics.igammac (a : ℝ) (x : ℝ) := by
    rw [Rat.cast_one, Numerics.igammac]
  rw [hvalue] at h
  exact h.clamp (by simpa using (Numerics.igammac_pos hreal hxreal.le).le)
    (by simpa using Numerics.igammac_le_one hreal hxreal.le)

/-- The enclosures of `P (a, x)` stay within `[0, 1]`. -/
theorem igamma_bounds (a x : ℚ) (ha : 0 < a) (n : ℕ) :
    0 ≤ (igamma a x ha n).lo ∧ (igamma a x ha n).hi ≤ 1 :=
  ⟨le_max_right _ _, min_le_right _ _⟩

/-- The enclosures of `Q (a, x)` stay within `[0, 1]`. -/
theorem igammac_bounds (a x : ℚ) (ha : 0 < a) (n : ℕ) :
    0 ≤ (igammac a x ha n).lo ∧ (igammac a x ha n).hi ≤ 1 :=
  ⟨le_max_right _ _, min_le_right _ _⟩

end FloatLib.Numerics.Enclosure
