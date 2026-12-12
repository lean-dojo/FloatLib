/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Interval.RoundingProof
public import FloatLib.Numerics.Enclosure.Rational.Converges
public import Mathlib.Analysis.SpecificLimits.Basic -- shake: keep (public reexport)

/-!
# Rational enclosures with short endpoints

Exact operations on rational enclosures make the endpoints longer at every step.
`RationalInterval.relativeHull interval bits` rounds both endpoints outward to about `bits`
significant bits with `Interval.roundDownRel` and `Interval.roundUpRel`, so the next operation
works on short numbers.

* `contains_relativeHull`: the hull contains every real of the interval.
* `sub_le_roundDownRel`, `roundUpRel_le_add`: each endpoint moves by at most `2 ^ (1 - bits)`
  times its magnitude.
* `sub_le_dyadicDown`, `dyadicUp_le_add`: rounding to a multiple of `2 ^ -n` moves a rational by
  at most `1 / 2 ^ n`.
* `half_le_relativeHull_lo`: from two bits on, the hull retains at least half of a positive
  lower endpoint.
* `RationalInterval.dyadicHull`, `Converges.dyadicHull`: enclosures that converge, each rounded
  outward to multiples of `2 ^ -(n + shift)`, still converge.
-/

@[expose] public section

open FloatLib.Numerics.Interval

namespace FloatLib.Numerics

/-- The grid step `2 ^ -relativeExponent bits q` is at most `2 |q| / 2 ^ bits` for `q ≠ 0`. -/
private theorem zpow_neg_relativeExponent_le (bits : ℕ) {q : ℚ} (hq : q ≠ 0) :
    ((2 : ℚ) ^ relativeExponent bits q)⁻¹ ≤ 2 * |q| / 2 ^ bits := by
  have hnum : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have hlow : ((2 : ℚ) ^ Nat.log2 q.num.natAbs) ≤ (q.num.natAbs : ℚ) := by
    exact_mod_cast Nat.log2_self_le hnum
  have hhigh : (q.den : ℚ) < 2 ^ (Nat.log2 q.den + 1) := by
    exact_mod_cast Nat.lt_log2_self (n := q.den)
  have hden : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have habs : |q| = (q.num.natAbs : ℚ) / q.den := by
    conv_lhs => rw [← Rat.num_div_den q]
    rw [abs_div, Nat.cast_natAbs, Int.cast_abs, abs_of_pos hden]
  have hpow : (2 : ℚ) ^ relativeExponent bits q =
      2 ^ bits * 2 ^ Nat.log2 q.den / 2 ^ Nat.log2 q.num.natAbs := by
    rw [relativeExponent_def, zpow_add₀ two_ne_zero, zpow_sub₀ two_ne_zero, zpow_natCast,
      zpow_natCast, zpow_natCast]
    ring
  have hstep : (2 : ℚ) ^ Nat.log2 q.num.natAbs * q.den ≤
      (q.num.natAbs : ℚ) * (2 * 2 ^ Nat.log2 q.den) := by
    rw [pow_succ] at hhigh
    nlinarith
  have hdiv : (2 : ℚ) ^ Nat.log2 q.num.natAbs ≤
      (q.num.natAbs : ℚ) * (2 * 2 ^ Nat.log2 q.den) / q.den := by
    rw [le_div_iff₀ hden]
    exact hstep
  rw [hpow, inv_div, habs]
  calc (2 : ℚ) ^ Nat.log2 q.num.natAbs / (2 ^ bits * 2 ^ Nat.log2 q.den)
      ≤ (q.num.natAbs : ℚ) * (2 * 2 ^ Nat.log2 q.den) / q.den /
          (2 ^ bits * 2 ^ Nat.log2 q.den) := div_le_div_of_nonneg_right hdiv (by positivity)
    _ = 2 * ((q.num.natAbs : ℚ) / q.den) / 2 ^ bits := by field_simp

namespace Interval

/-- Rounding down to about `bits` significant bits lowers `q` by at most `2 |q| / 2 ^ bits`. -/
theorem sub_le_roundDownRel (bits : ℕ) (q : ℚ) : q - 2 * |q| / 2 ^ bits ≤ roundDownRel bits q := by
  by_cases hq : q = 0
  · subst hq
    simp [roundDownRel_def]
  have hpos : (0 : ℚ) < 2 ^ relativeExponent bits q := zpow_pos two_pos _
  have hfloor : q * 2 ^ relativeExponent bits q - 1 <
      (⌊q * 2 ^ relativeExponent bits q⌋ : ℚ) := Int.sub_one_lt_floor _
  have hstep := zpow_neg_relativeExponent_le bits hq
  have hlow : q - ((2 : ℚ) ^ relativeExponent bits q)⁻¹ ≤ roundDownRel bits q := by
    rw [roundDownRel_def, le_div_iff₀ hpos, sub_mul, inv_mul_cancel₀ hpos.ne']
    exact hfloor.le
  linarith

/-- Rounding up to about `bits` significant bits raises `q` by at most `2 |q| / 2 ^ bits`. -/
theorem roundUpRel_le_add (bits : ℕ) (q : ℚ) : roundUpRel bits q ≤ q + 2 * |q| / 2 ^ bits := by
  by_cases hq : q = 0
  · subst hq
    simp [roundUpRel_def]
  have hpos : (0 : ℚ) < 2 ^ relativeExponent bits q := zpow_pos two_pos _
  have hceil : (⌈q * 2 ^ relativeExponent bits q⌉ : ℚ) <
      q * 2 ^ relativeExponent bits q + 1 := Int.ceil_lt_add_one _
  have hstep := zpow_neg_relativeExponent_le bits hq
  have hhigh : roundUpRel bits q ≤ q + ((2 : ℚ) ^ relativeExponent bits q)⁻¹ := by
    rw [roundUpRel_def, div_le_iff₀ hpos, add_mul, inv_mul_cancel₀ hpos.ne']
    exact hceil.le
  linarith

/-- Rounding down to a multiple of `2 ^ -n` lowers `q` by at most `1 / 2 ^ n`. -/
theorem sub_le_dyadicDown (n : ℕ) (q : ℚ) : q - 1 / 2 ^ n ≤ dyadicDown n q := by
  have hexpand : (q - 1 / 2 ^ n) * 2 ^ n = q * 2 ^ n - 1 := by field_simp
  rw [dyadicDown_def, zpow_natCast, le_div_iff₀ (by positivity), hexpand]
  exact (Int.sub_one_lt_floor (q * 2 ^ n)).le

/-- Rounding up to a multiple of `2 ^ -n` raises `q` by at most `1 / 2 ^ n`. -/
theorem dyadicUp_le_add (n : ℕ) (q : ℚ) : dyadicUp n q ≤ q + 1 / 2 ^ n := by
  have hexpand : (q + 1 / 2 ^ n) * 2 ^ n = q * 2 ^ n + 1 := by field_simp
  rw [dyadicUp_def, zpow_natCast, div_le_iff₀ (by positivity), hexpand]
  exact (Int.ceil_lt_add_one (q * 2 ^ n)).le

end Interval

namespace RationalInterval

/-- The interval with both endpoints rounded outward to about `bits` significant bits. -/
def relativeHull (interval : RationalInterval) (bits : ℕ) : RationalInterval :=
  Interval.relativeHull bits interval

/-- The hull contains every real of the interval. -/
theorem contains_relativeHull {interval : RationalInterval} {x : ℝ} (h : interval.Contains x)
    (bits : ℕ) : (interval.relativeHull bits).Contains x :=
  (contains_iff_containsReal _ _).2
    (Interval.containsReal_relativeHull bits ((contains_iff_containsReal _ _).1 h))

/-- From two bits on, the hull of an interval with a positive lower end has a lower end of at
least half of it. -/
theorem half_le_relativeHull_lo {interval : RationalInterval} (hlo : 0 < interval.lo) {bits : ℕ}
    (hbits : 2 ≤ bits) : interval.lo / 2 ≤ (interval.relativeHull bits).lo := by
  have h := sub_le_roundDownRel bits interval.lo
  rw [abs_of_pos hlo] at h
  have hpow : (4 : ℚ) ≤ 2 ^ bits := by
    calc (4 : ℚ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ bits := pow_le_pow_right₀ (by norm_num) hbits
  have hquotient : 2 * interval.lo / 2 ^ bits ≤ interval.lo / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  change interval.lo / 2 ≤ roundDownRel bits interval.lo
  linarith

/-- The interval with both endpoints rounded outward to multiples of `2 ^ -n`. -/
def dyadicHull (interval : RationalInterval) (n : ℕ) : RationalInterval :=
  Interval.dyadicHull n interval

/-- The hulls of enclosures that converge to `x`, the enclosure `n` rounded to multiples of
`2 ^ -(n + shift)`, converge to `x`: the endpoints stay short and move by less and less. -/
theorem Converges.dyadicHull {intervals : ℕ → RationalInterval} {x : ℝ}
    (h : Converges intervals x) (shift : ℕ) :
    Converges (fun n => (intervals n).dyadicHull (n + shift)) x := by
  have hpow : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / 2 ^ (n + shift)) Filter.atTop (nhds 0) :=
    (tendsto_const_div_two_pow 1).comp (Filter.tendsto_add_atTop_nat shift)
  have hdown : ∀ n : ℕ, ((intervals n).lo : ℝ) - 1 / 2 ^ (n + shift) ≤
      ((dyadicDown (n + shift : ℕ) (intervals n).lo : ℚ) : ℝ) := fun n => by
    have hrational := sub_le_dyadicDown (n + shift) (intervals n).lo
    have hreal := Rat.cast_le (K := ℝ).mpr hrational
    push_cast at hreal
    exact hreal
  have hup : ∀ n : ℕ, ((dyadicUp (n + shift : ℕ) (intervals n).hi : ℚ) : ℝ) ≤
      ((intervals n).hi : ℝ) + 1 / 2 ^ (n + shift) := fun n => by
    have hrational := dyadicUp_le_add (n + shift) (intervals n).hi
    have hreal := Rat.cast_le (K := ℝ).mpr hrational
    push_cast at hreal
    exact hreal
  have hle : ∀ n : ℕ, ((dyadicDown (n + shift : ℕ) (intervals n).lo : ℚ) : ℝ) ≤
      ((intervals n).lo : ℝ) := fun n =>
    Rat.cast_le (K := ℝ).mpr (dyadicDown_le _ _)
  have hge : ∀ n : ℕ, ((intervals n).hi : ℝ) ≤
      ((dyadicUp (n + shift : ℕ) (intervals n).hi : ℚ) : ℝ) := fun n =>
    Rat.cast_le (K := ℝ).mpr (le_dyadicUp _ _)
  refine ⟨fun n => ⟨(hle n).trans (h.contains n).1, (h.contains n).2.trans (hge n)⟩, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h.lo.sub hpow) h.lo
      hdown hle
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le h.hi (by simpa using h.hi.add hpow)
      hge hup

end RationalInterval

end FloatLib.Numerics
