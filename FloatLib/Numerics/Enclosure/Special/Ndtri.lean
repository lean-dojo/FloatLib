/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Elementary.Image
public import FloatLib.Numerics.Enclosure.Increasing
public import FloatLib.Numerics.Enclosure.Interval.Rounding
public import FloatLib.Numerics.Enclosure.Special.Ndtr
public import FloatLib.Numerics.SpecialFunctions.Ndtri

/-!
# Enclosures of the inverse of the normal distribution function

`Enclosure.ndtri p` are rational enclosures of `Numerics.ndtri p` at a rational `p` of `(0, 1)`,
and they converge to it (`converges_ndtri`). They are an instance of `Increasing.inverseNear`:
the normal distribution function strictly increases, and `Enclosure.ndtr` are its enclosures at
every rational (`ndtrIncreasing`).

For `0 < p ≤ 1 / 2` the value is in the bracket `[ndtriBound p, 0]`, where the bound is minus a
natural `b` with `b² > 2 k` and `2 ^ k > 1 / (2 p)`, so that `ndtr (-b) ≤ exp (-b² / 2) / 2 ≤ p`.
The index of the enclosure grows by the number of binary digits of `1 / (1 / 2 - p)`, so that it
is narrow relative to a value near zero. For `1 / 2 < p < 1` the enclosures are the negated
ones of `1 - p`.

The guesses are steps of Newton's iteration for `log (ndtr x) = log p`,
`x - (log (ndtr x) - log p) ndtr x √(2 π) exp (x² / 2)`, on lower ends and midpoints of
enclosures (`ndtriNewton`, through `iterateLevels`). The logarithm makes the equation nearly
quadratic in the tail, where the iteration for `ndtr x = p` itself moves by `1 / |x|` a step. The
iteration has no proof and needs none.
-/

@[expose] public section

namespace FloatLib.Numerics.Enclosure

open Filter RationalInterval
open scoped Topology

/-- The normal distribution function with its enclosures at the rationals, on an interval with
distinct ends. -/
def ndtrIncreasing {lo hi : ℚ} (h : lo < hi) : Increasing lo hi :=
  ⟨ndtr, h, Numerics.ndtr, Numerics.strictMono_ndtr.strictMonoOn _,
    fun q _ _ => converges_ndtr q⟩

/-- The enclosures of `ndtrIncreasing` are those of the normal distribution function. -/
theorem ndtrIncreasing_encloses {lo hi : ℚ} (h : lo < hi) :
    (ndtrIncreasing h).Encloses Numerics.ndtr :=
  ⟨Numerics.strictMono_ndtr.strictMonoOn _, fun q _ _ => converges_ndtr q⟩

/-- The number of binary digits of `⌈1 / (2 p)⌉`. The density at `ndtri p` is above
`2 ^ -ndtriDigits p`, up to a small factor. -/
def ndtriDigits (p : ℚ) : ℕ :=
  Nat.log2 ⌈1 / (2 * p)⌉.toNat + 1

/-- A lower bound of `ndtri p` for `0 < p < 1`: minus the natural `√(2 k) + 1`, rounded down,
for `k = ndtriDigits p`. -/
def ndtriBound (p : ℚ) : ℚ :=
  -((Nat.sqrt (2 * ndtriDigits p) + 1 : ℕ) : ℚ)

/-- The bound is negative. -/
theorem ndtriBound_neg (p : ℚ) : ndtriBound p < 0 := by
  have hpositive : (0 : ℚ) < ((Nat.sqrt (2 * ndtriDigits p) + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.succ_pos _
  unfold ndtriBound
  linarith

/-- `ndtriBound p ≤ ndtri p` for `0 < p < 1`. -/
theorem ndtriBound_le_ndtri {p : ℚ} (h0 : 0 < p) (h1 : p < 1) :
    (ndtriBound p : ℝ) ≤ Numerics.ndtri (p : ℝ) := by
  have hreal0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast h0
  have hreal1 : (p : ℝ) < 1 := by exact_mod_cast h1
  have hceil : 1 / (2 * p) ≤ (⌈1 / (2 * p)⌉.toNat : ℚ) := by
    refine (Int.le_ceil (1 / (2 * p))).trans ?_
    exact_mod_cast Int.self_le_toNat ⌈1 / (2 * p)⌉
  have hlog : (⌈1 / (2 * p)⌉.toNat : ℚ) < 2 ^ ndtriDigits p := by
    exact_mod_cast Nat.lt_log2_self (n := ⌈1 / (2 * p)⌉.toNat)
  have hbound : (1 : ℚ) / 2 ^ ndtriDigits p ≤ 2 * p := by
    have hlt := lt_of_le_of_lt hceil hlog
    rw [div_lt_iff₀ (by positivity)] at hlt
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hcast := Rat.cast_le (K := ℝ).mpr hbound
  push_cast at hcast
  have hdigits : 1 ≤ ndtriDigits p := Nat.succ_le_succ (Nat.zero_le _)
  have hsqrt : 1 ≤ Nat.sqrt (2 * ndtriDigits p) := Nat.sqrt_pos.mpr (by omega)
  unfold ndtriBound
  rw [Rat.cast_neg, Rat.cast_natCast]
  exact Numerics.neg_natCast_le_ndtri hreal0 hreal1 (Nat.succ_le_succ hsqrt)
    (Nat.lt_succ_sqrt' (2 * ndtriDigits p)).le hcast

/-- One step of Newton's iteration for `log (ndtr x) = log p` from an approximation `value` of
`ndtr x`: `x - (log value - log p) value √(2 π) exp (x² / 2)`, with lower ends of enclosures at
`index`, rounded down to a multiple of `2 ^ -index`. Where the approximation is not positive
the step stays at `x`. A guess, with no proof. -/
def ndtriNewtonAt (p : ℚ) (index : ℕ) (x value : ℚ) : ℚ :=
  if 0 < value then
    Interval.dyadicDown index
      (x - ((log value index).lo - (log p index).lo) * value *
        (4 * (sqrtHalf index).lo * (sqrtPiQuarter index).lo) * (exp (x * x / 2) index).lo)
  else x

/-- One step of Newton's iteration for `log (ndtr x) = log p`, from the midpoint of the
enclosure of `ndtr x` at `index`, rounded down to a multiple of `2 ^ -index`. -/
def ndtriNewton (p : ℚ) (index : ℕ) (x : ℚ) : ℚ :=
  ndtriNewtonAt p index x
    (Interval.dyadicDown index (((ndtr x index).lo + (ndtr x index).hi) / 2))

/-- Enclosures of `ndtri p` for `0 < p ≤ 1 / 2`: those of `Increasing.inverseNear` in the
bracket `[ndtriBound p, 0]`, at an index that grows by the binary digits of `1 / (1 / 2 - p)`.
The guesses are Newton steps from the lower end of the bracket, with `ndtriDigits p + 2` more
digits in the enclosures than in the guess, which the division by the density costs. -/
def ndtriLower (p : ℚ) (n : ℕ) : RationalInterval :=
  (ndtrIncreasing (ndtriBound_neg p)).inverseNear p
    (fun m => iterateLevels (ndtriNewton p) (ndtriDigits p + 2) (ndtriBound p) 64 (m + 3))
    (fun m => m + ndtriDigits p + 8)
    (n + Nat.log2 ((1 / 2 - p).den / (1 / 2 - p).num.natAbs))

/-- Enclosures of `Numerics.ndtri p` at a rational `p` of `(0, 1)`. -/
def ndtri (p : ℚ) (n : ℕ) : RationalInterval :=
  if 1 / 2 < p then (ndtriLower (1 - p) n).neg else ndtriLower p n

/-- The enclosures of `ndtri p` converge for `0 < p ≤ 1 / 2`. -/
theorem converges_ndtriLower {p : ℚ} (h0 : 0 < p) (h1 : p ≤ 1 / 2) :
    Converges (ndtriLower p) (Numerics.ndtri (p : ℝ)) := by
  have hreal0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast h0
  have hhalf := Rat.cast_le (K := ℝ).mpr h1
  push_cast at hhalf
  have hreal1 : (p : ℝ) < 1 := by linarith
  have hupper : Numerics.ndtri (p : ℝ) ≤ ((0 : ℚ) : ℝ) := by
    rw [Rat.cast_zero, Numerics.ndtri_le_iff hreal0 hreal1, Numerics.ndtr_zero]
    exact hhalf
  exact ((ndtrIncreasing (ndtriBound_neg p)).converges_inverseNear
    (ndtrIncreasing_encloses _) ⟨ndtriBound_le_ndtri h0 (by linarith), hupper⟩
    (Numerics.ndtr_ndtri hreal0 hreal1) _ _).comp (tendsto_add_atTop_nat _)

/--
**The enclosures of the inverse of the normal distribution function converge.** At every
rational `p` with `0 < p < 1`, the enclosures `Enclosure.ndtri p` contain `Numerics.ndtri p`,
and their endpoints tend to it.
-/
theorem converges_ndtri {p : ℚ} (h0 : 0 < p) (h1 : p < 1) :
    Converges (ndtri p) (Numerics.ndtri (p : ℝ)) := by
  by_cases hupper : 1 / 2 < p
  · have hfun : ndtri p = fun n => (ndtriLower (1 - p) n).neg := by
      funext n
      simp only [ndtri, hupper, ↓reduceIte]
    have hreal0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast h0
    have hreal1 : (p : ℝ) < 1 := by exact_mod_cast h1
    have h := (converges_ndtriLower (p := 1 - p) (by linarith) (by linarith)).neg
    rw [Rat.cast_sub, Rat.cast_one, Numerics.ndtri_one_sub hreal0 hreal1, neg_neg] at h
    rw [hfun]
    exact h
  · have hfun : ndtri p = ndtriLower p := by
      funext n
      simp only [ndtri, hupper, ↓reduceIte]
    rw [hfun]
    exact converges_ndtriLower h0 (not_lt.mp hupper)

end FloatLib.Numerics.Enclosure
