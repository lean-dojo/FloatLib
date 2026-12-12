/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Elementary.Image -- shake: keep (public reexport)
public import FloatLib.Numerics.Enclosure.Increasing
public import FloatLib.Numerics.Enclosure.Interval.Rounding
public import FloatLib.Numerics.Enclosure.Special.Erf
public import FloatLib.Numerics.SpecialFunctions.ErfInv

/-!
# Enclosures of the inverse error function

`Enclosure.erfInv y` are rational enclosures of `Numerics.erfInv y` at a rational `y` of
`(-1, 1)`, and they converge to it (`converges_erfInv`). They are an instance of
`Increasing.inverse`: the error function strictly increases, and `Enclosure.erf` are its
enclosures at every rational (`erfIncreasing`).

The value is in a bracket. For `0 < y < 1` it is `[7 / 8 * y, erfInvBound y]`, where the bound
is `2 y` up to `y = 1 / 4` and beyond that the natural `b` with `b² > k`, `2 ^ k > 1 / (1 - y)`,
so that `erfc b ≤ exp (-b²) < 1 - y`. The index of the enclosure grows by the number of binary
digits of `1 / y`, so that it is narrow relative to a small `y`. A negative `y` takes the
negated enclosures of `-y`.

The enclosures are those of `Increasing.inverseNear`, with guesses from Newton's iteration
`x + (y - erf x) √(π / 4) exp (x²)` on midpoints of enclosures (`erfInvNewton`, through
`iterateLevels`). The iteration has no proof and needs none: two enclosures of `erf` next to the
guess decide whether it is taken, and the search of `Increasing.inverse` is behind it.
-/

@[expose] public section

namespace FloatLib.Numerics.Enclosure

open Filter RationalInterval
open scoped Topology

/-- The error function with its enclosures at the rationals, on an interval with distinct
ends. -/
def erfIncreasing {lo hi : ℚ} (h : lo < hi) : Increasing lo hi :=
  ⟨erf, h, Numerics.erf, Numerics.strictMono_erf.strictMonoOn _, fun q _ _ => converges_erf q⟩

/-- The enclosures of `erfIncreasing` are those of the error function. -/
theorem erfIncreasing_encloses {lo hi : ℚ} (h : lo < hi) :
    (erfIncreasing h).Encloses Numerics.erf :=
  ⟨Numerics.strictMono_erf.strictMonoOn _, fun q _ _ => converges_erf q⟩

/-- The number of binary digits of `⌈1 / (1 - y)⌉`, the extra precision of the guesses of
`erfInv y`. A guess is accepted by enclosures, so no statement depends on this number. -/
def erfInvDigits (y : ℚ) : ℕ :=
  Nat.log2 ⌈1 / (1 - y)⌉.toNat + 1

/-- An upper bound of `erfInv y` for `0 ≤ y < 1`: `2 y` up to `1 / 4`, and then the natural
`√k + 1`, rounded down, for `k = erfInvDigits y`. -/
def erfInvBound (y : ℚ) : ℚ :=
  if y ≤ 1 / 4 then 2 * y
  else ((Nat.sqrt (erfInvDigits y) + 1 : ℕ) : ℚ)

/-- `erfInv y ≤ erfInvBound y` for `0 ≤ y < 1`. -/
theorem erfInv_le_erfInvBound {y : ℚ} (h0 : 0 ≤ y) (h1 : y < 1) :
    Numerics.erfInv (y : ℝ) ≤ (erfInvBound y : ℝ) := by
  have hreal0 : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast h0
  have hreal1 : (y : ℝ) < 1 := by exact_mod_cast h1
  unfold erfInvBound erfInvDigits
  split_ifs with hsmall
  · have hquarter := Rat.cast_le (K := ℝ).mpr hsmall
    push_cast at hquarter ⊢
    exact Numerics.erfInv_le_two_mul hreal0 hquarter
  · have hy : |(y : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, hreal1⟩
    have hceil : 1 / (1 - y) ≤ (⌈1 / (1 - y)⌉.toNat : ℚ) := by
      refine (Int.le_ceil (1 / (1 - y))).trans ?_
      exact_mod_cast Int.self_le_toNat ⌈1 / (1 - y)⌉
    have hlog : ⌈1 / (1 - y)⌉.toNat < 2 ^ (Nat.log2 ⌈1 / (1 - y)⌉.toNat + 1) :=
      Nat.lt_log2_self
    have hsqrt := Nat.lt_succ_sqrt' (Nat.log2 ⌈1 / (1 - y)⌉.toNat + 1)
    have hpower : ⌈1 / (1 - y)⌉.toNat <
        2 ^ ((Nat.sqrt (Nat.log2 ⌈1 / (1 - y)⌉.toNat + 1) + 1) ^ 2) :=
      hlog.trans (Nat.pow_lt_pow_right (by norm_num) hsqrt)
    have hrational : 1 / (1 - y) <
        (2 : ℚ) ^ ((Nat.sqrt (Nat.log2 ⌈1 / (1 - y)⌉.toNat + 1) + 1) ^ 2) :=
      lt_of_le_of_lt hceil (by exact_mod_cast hpower)
    have hgap : (0 : ℚ) < 1 - y := sub_pos.mpr h1
    have hbound : (1 : ℚ) / 2 ^ ((Nat.sqrt (Nat.log2 ⌈1 / (1 - y)⌉.toNat + 1) + 1) ^ 2) <
        1 - y := by
      rw [div_lt_iff₀ hgap] at hrational
      rw [div_lt_iff₀ (by positivity), mul_comm]
      exact hrational
    have hcast := Rat.cast_lt (K := ℝ).mpr hbound
    push_cast at hcast
    rw [Rat.cast_natCast]
    exact (Numerics.erfInv_lt_natCast hy (Nat.succ_le_succ (Nat.zero_le _)) hcast).le

/-- The bracket of `erfInv y` has distinct ends for `0 < y < 1`. -/
theorem lt_erfInvBound {y : ℚ} (h0 : 0 < y) (h1 : y < 1) : 7 / 8 * y < erfInvBound y := by
  unfold erfInvBound
  split_ifs
  · linarith
  · have hone : (1 : ℚ) ≤ ((Nat.sqrt (erfInvDigits y) + 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    linarith

/-- One step of Newton's iteration for `erf x = y`, `x + (y - erf x) √(π / 4) exp (x²)`, with
midpoints and lower ends of the enclosures at `index`, rounded down to a multiple of
`2 ^ -index`. A guess, with no proof. -/
def erfInvNewton (y : ℚ) (index : ℕ) (x : ℚ) : ℚ :=
  Interval.dyadicDown index
    (x + (y - ((erf x index).lo + (erf x index).hi) / 2) * (sqrtPiQuarter index).lo *
      (exp (x * x) index).lo)

/-- Enclosures of `erfInv y` for `0 ≤ y < 1`: those of `Increasing.inverseNear` in the bracket
`[7 / 8 * y, erfInvBound y]`, at an index that grows by the binary digits of `1 / y`. The
guesses are Newton steps from the lower end of the bracket, with `erfInvDigits y` more digits in
the enclosures than in the guess, which the division by the slope of the error function costs.
At zero, the point zero. -/
def erfInvNonneg (y : ℚ) (n : ℕ) : RationalInterval :=
  if h : 7 / 8 * y < erfInvBound y then
    (erfIncreasing h).inverseNear y
      (fun m => iterateLevels (erfInvNewton y) (erfInvDigits y) (7 / 8 * y) 64 (m + 3))
      (fun m => m + erfInvDigits y + 6) (n + Nat.log2 (y.den / y.num.natAbs))
  else point 0

/-- Enclosures of `Numerics.erfInv y` at a rational `y` of `(-1, 1)`. -/
def erfInv (y : ℚ) (n : ℕ) : RationalInterval :=
  if y < 0 then (erfInvNonneg (-y) n).neg else erfInvNonneg y n

/-- The enclosures of `erfInv y` converge for `0 ≤ y < 1`. -/
theorem converges_erfInvNonneg {y : ℚ} (h0 : 0 ≤ y) (h1 : y < 1) :
    Converges (erfInvNonneg y) (Numerics.erfInv (y : ℝ)) := by
  rcases h0.eq_or_lt with rfl | hpos
  · have hfun : erfInvNonneg 0 = fun _ => point 0 := by
      funext n
      simp [erfInvNonneg, erfInvBound]
    have h := Converges.const 0
    rw [Rat.cast_zero] at h
    rw [hfun, Rat.cast_zero, Numerics.erfInv_zero]
    exact h
  · have hbracket := lt_erfInvBound hpos h1
    have hfun : erfInvNonneg y = fun n =>
        (erfIncreasing hbracket).inverseNear y
          (fun m => iterateLevels (erfInvNewton y) (erfInvDigits y) (7 / 8 * y) 64 (m + 3))
          (fun m => m + erfInvDigits y + 6) (n + Nat.log2 (y.den / y.num.natAbs)) := by
      funext n
      simp only [erfInvNonneg, hbracket, ↓reduceDIte]
    have hreal0 : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast h0
    have hreal1 : (y : ℝ) < 1 := by exact_mod_cast h1
    have hy : |(y : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, hreal1⟩
    have hlower : ((7 / 8 * y : ℚ) : ℝ) ≤ Numerics.erfInv (y : ℝ) := by
      push_cast
      exact Numerics.mul_le_erfInv hreal0 hreal1
    rw [hfun]
    exact ((erfIncreasing hbracket).converges_inverseNear (erfIncreasing_encloses hbracket)
      ⟨hlower, erfInv_le_erfInvBound h0 h1⟩ (Numerics.erf_erfInv hy) _ _).comp
        (tendsto_add_atTop_nat _)

/--
**The enclosures of the inverse error function converge.** At every rational `y` with `|y| < 1`,
the enclosures `Enclosure.erfInv y` contain `Numerics.erfInv y`, and their endpoints tend to it.
-/
theorem converges_erfInv {y : ℚ} (hy : |y| < 1) :
    Converges (erfInv y) (Numerics.erfInv (y : ℝ)) := by
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp hy
  by_cases hneg : y < 0
  · have hfun : erfInv y = fun n => (erfInvNonneg (-y) n).neg := by
      funext n
      simp only [erfInv, hneg, ↓reduceIte]
    have hreal : |(y : ℝ)| < 1 := by exact_mod_cast hy
    have h := (converges_erfInvNonneg (y := -y) (by linarith) (by linarith)).neg
    rw [Rat.cast_neg, Numerics.erfInv_neg hreal, neg_neg] at h
    rw [hfun]
    exact h
  · have hfun : erfInv y = erfInvNonneg y := by
      funext n
      simp only [erfInv, hneg, ↓reduceIte]
    rw [hfun]
    exact converges_erfInvNonneg (not_lt.mp hneg) hhigh

end FloatLib.Numerics.Enclosure
