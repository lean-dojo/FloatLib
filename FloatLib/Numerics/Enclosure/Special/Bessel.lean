/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Elementary.Image
public import FloatLib.Numerics.Enclosure.Special.Hypergeometric
public import FloatLib.Numerics.SpecialFunctions.Bessel

/-!
# Rational enclosures of the Bessel functions of natural order

`Enclosure.besselJ n x` and `Enclosure.besselI n x` enclose `Numerics.besselJ n x`, which is
Mathlib's `Complex.besselJ` at a real argument, and `Numerics.besselI n x`, at every rational
`x`, and the enclosures converge (`converges_besselJ`, `converges_besselI`). Both functions are
`(x / 2) ^ n / n !` times the hypergeometric series `₀F₁ (; n + 1; z)` at `z = ∓(x / 2) ^ 2`,
so both are instances of `Enclosure.hypergeometricSeries`, with the ratio bound `|z| / (k + 1)`.

The sign of both is that of `(x / 2) ^ n` where the series is positive: for `I_n` at every
`x ≠ 0` (`besselI_ne_zero`, `besselI_neg_iff`), and for `J_n` at `0 < |x| ≤ 1`
(`besselJ_ne_zero`, `besselJ_neg_iff`), before its first zero.

The series of `J_n` alternates with terms as large as `exp |x|`, so the evaluation is meant for
arguments of moderate size.

`Enclosure.besselIe n x` encloses the scaled function `Numerics.besselIe n x = exp (-|x|) I_n x`:
the products of enclosures of `exp (-|x|)` and of `I_n x`, which converge
(`converges_besselIe`). It has the sign of `I_n x` (`besselIe_ne_zero`, `besselIe_neg_iff`).
-/

@[expose] public section

namespace FloatLib.Numerics.Enclosure

open RationalInterval

/-- The ratios of the series `₀F₁ (; n + 1; z)` are at most `|z| / (k + 1) ^ 2` in magnitude. -/
theorem abs_hypergeometricRatio_nil_singleton_le (n : ℕ) (z : ℚ) (k : ℕ) :
    |hypergeometricRatio [] [(n : ℚ) + 1] z k| ≤ |z| / ((k : ℚ) + 1) ^ 2 := by
  have hk : (0 : ℚ) < (k : ℚ) + 1 := by positivity
  have hn : (k : ℚ) + 1 ≤ (n : ℚ) + 1 + k := by linarith [Nat.cast_nonneg (α := ℚ) n]
  rw [hypergeometricRatio_def]
  simp only [List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one]
  rw [abs_div, abs_of_pos (mul_pos hk (by linarith)), pow_two]
  exact div_le_div_of_nonneg_left (abs_nonneg z) (mul_pos hk hk)
    (mul_le_mul_of_nonneg_left hn hk.le)

/-- The series `₀F₁ (; n + 1; z) = ∑ z ^ k / (k ! (n + 1) (n + 2) ⋯ (n + k))`, as a series with
rational term ratios, which are at most `1 / 2` from the index `√⌈2 |z|⌉` on. -/
def besselSeries (n : ℕ) (z : ℚ) : RatioSeries :=
  RatioSeries.ofQuadraticDecay (hypergeometricRatio [] [(n : ℚ) + 1] z) |z|
    (abs_hypergeometricRatio_nil_singleton_le n z)

/-- The lower parameter `n + 1` is not zero or a negative integer. -/
private theorem lower_ne (n : ℕ) : ∀ q ∈ [(n : ℚ) + 1], ∀ m : ℕ, q ≠ -(m : ℚ) := by
  intro q hq m h
  rw [List.mem_singleton] at hq
  subst hq
  linarith [Nat.cast_nonneg (α := ℚ) n, Nat.cast_nonneg (α := ℚ) m]

/-- The enclosures of `besselSeries n z` converge to `₀F₁ (; n + 1; z)`. -/
theorem converges_besselSeries (n : ℕ) (z : ℚ) :
    Converges (besselSeries n z).enclosure (Numerics.hypergeometric [] [(n : ℚ) + 1] z) :=
  converges_hypergeometric (by simp) (lower_ne n) z rfl

/-- The factor `(x / 2) ^ n / n !` of both Bessel functions. -/
def besselFactor (n : ℕ) (x : ℚ) : ℚ :=
  (x / 2) ^ n / n.factorial

/-- An enclosure of `J_n x` at the precision `precision`, at every rational `x`. -/
def besselJ (n : ℕ) (x : ℚ) (precision : Nat) : RationalInterval :=
  ((besselSeries n (-(x / 2) ^ 2)).enclosure precision).scale (besselFactor n x)

/-- An enclosure of `I_n x` at the precision `precision`, at every rational `x`. -/
def besselI (n : ℕ) (x : ℚ) (precision : Nat) : RationalInterval :=
  ((besselSeries n ((x / 2) ^ 2)).enclosure precision).scale (besselFactor n x)

/-- **The enclosures of `J_n` converge.** At every rational `x`, the enclosures
`Enclosure.besselJ n x` contain `Numerics.besselJ n x`, and their endpoints tend to it. -/
theorem converges_besselJ (n : ℕ) (x : ℚ) :
    Converges (besselJ n x) (Numerics.besselJ n x) := by
  have h := (converges_besselSeries n (-(x / 2) ^ 2)).scale (besselFactor n x)
  rw [besselJ_eq_hypergeometric]
  simp only [besselFactor] at h
  push_cast at h
  exact h

/-- **The enclosures of `I_n` converge.** At every rational `x`, the enclosures
`Enclosure.besselI n x` contain `Numerics.besselI n x`, and their endpoints tend to it. -/
theorem converges_besselI (n : ℕ) (x : ℚ) :
    Converges (besselI n x) (Numerics.besselI n x) := by
  have h := (converges_besselSeries n ((x / 2) ^ 2)).scale (besselFactor n x)
  rw [Numerics.besselI]
  simp only [besselFactor] at h
  push_cast at h
  exact h

/-! ## Signs -/

/-- `₀F₁ (; n + 1; z)` is at least one at a rational `z ≥ 0`: its terms are not negative. -/
theorem one_le_hypergeometric_nil_singleton (n : ℕ) {z : ℚ} (hz : 0 ≤ z) :
    1 ≤ Numerics.hypergeometric [] [(n : ℚ) + 1] z := by
  have hsum := hasSum_hypergeometric (a := []) (b := [(n : ℚ) + 1]) (by simp) (lower_ne n) z
  have hterm : ∀ k, (0 : ℚ) ≤ hypergeometricRatio [] [(n : ℚ) + 1] z k := by
    intro k
    rw [hypergeometricRatio_def]
    simp only [List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one]
    have hn : (0 : ℚ) < ((k : ℚ) + 1) * ((n : ℚ) + 1 + k) := by positivity
    exact div_nonneg hz hn.le
  have h := sum_le_hasSum {0} (fun k _ => by
    have hprod : (0 : ℚ) ≤ ∏ j ∈ Finset.range k, hypergeometricRatio [] [(n : ℚ) + 1] z j :=
      Finset.prod_nonneg fun j _ => hterm j
    exact_mod_cast hprod) hsum
  simpa using h

/-- `₀F₁ (; n + 1; z)` is at least one half at a rational `z` with `|z| ≤ 1 / 4`: from its second
term on the terms halve. -/
theorem half_le_hypergeometric_nil_singleton (n : ℕ) {z : ℚ} (hz : |z| ≤ 1 / 4) :
    1 / 2 ≤ Numerics.hypergeometric [] [(n : ℚ) + 1] z := by
  have hsum := hasSum_hypergeometric (a := []) (b := [(n : ℚ) + 1]) (by simp) (lower_ne n) z
  have hratio : ∀ k, |hypergeometricRatio [] [(n : ℚ) + 1] z k| ≤ 1 / 4 := fun k =>
    (abs_hypergeometricRatio_nil_singleton_le n z k).trans
      ((div_le_self (abs_nonneg z)
        (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℚ) k]))).trans hz)
  let series : RatioSeries :=
    { ratio := hypergeometricRatio [] [(n : ℚ) + 1] z
      start := 1
      decay := 1 / 2
      decay_nonneg := by norm_num
      decay_lt_one := by norm_num
      ratio_le := fun k _ => (hratio k).trans (by norm_num) }
  have htail := series.abs_sub_partialSum_le hsum 0
  have hcount : series.count 0 = 2 := rfl
  have hpartial : series.partialSum (series.count 0) =
      1 + hypergeometricRatio [] [(n : ℚ) + 1] z 0 := by
    rw [RatioSeries.partialSum_eq_sum, hcount]
    simp [RatioSeries.term, Finset.sum_range_succ, series]
  have hbound : series.tailBound 0 ≤ 1 / 8 := by
    rw [RatioSeries.tailBound, RatioSeries.termAt_eq_term, hcount]
    have hterm : series.term 2 = hypergeometricRatio [] [(n : ℚ) + 1] z 0 *
        hypergeometricRatio [] [(n : ℚ) + 1] z 1 := by
      simp [RatioSeries.term, Finset.prod_range_succ, series]
    have hgap : (1 : ℚ) - series.decay = 1 / 2 := by norm_num [series]
    rw [hterm, hgap, abs_mul, div_le_iff₀ (by norm_num)]
    have hproduct := mul_le_mul (hratio 0) (hratio 1) (abs_nonneg _) (by norm_num)
    linarith
  have hboundReal := Rat.cast_le (K := ℝ).mpr hbound
  have hfirst := Rat.cast_le (K := ℝ).mpr (neg_abs_le (hypergeometricRatio [] [(n : ℚ) + 1] z 0))
  have hfirstBound := Rat.cast_le (K := ℝ).mpr (hratio 0)
  push_cast at hboundReal hfirst hfirstBound
  rw [hpartial] at htail
  push_cast at htail
  linarith [(abs_le.mp (htail.trans hboundReal)).1]

/-- The factor `(x / 2) ^ n / n !` is not zero at `x ≠ 0`. -/
theorem besselFactor_ne_zero (n : ℕ) {x : ℚ} (hx : x ≠ 0) : besselFactor n x ≠ 0 := by
  have hfactorial : (n.factorial : ℚ) ≠ 0 := by positivity
  exact div_ne_zero (pow_ne_zero n (div_ne_zero hx two_ne_zero)) hfactorial

/-- The factor `(x / 2) ^ n / n !` is negative exactly for a negative `x` and an odd `n`. -/
theorem besselFactor_neg_iff (n : ℕ) (x : ℚ) : besselFactor n x < 0 ↔ x < 0 ∧ n % 2 = 1 := by
  have hfactorial : (0 : ℚ) < n.factorial := by positivity
  rw [besselFactor, div_lt_iff₀ hfactorial, zero_mul]
  rcases Nat.even_or_odd n with heven | hodd
  · have hmod : ¬n % 2 = 1 := by
      rw [← Nat.odd_iff]
      exact Nat.not_odd_iff_even.mpr heven
    exact ⟨fun h => absurd (heven.pow_nonneg (x / 2)) (not_le.mpr h), fun h => absurd h.2 hmod⟩
  · rw [hodd.pow_neg_iff]
    exact ⟨fun h => ⟨by linarith, Nat.odd_iff.mp hodd⟩, fun h => by linarith [h.1]⟩

/-- A product with a positive right factor is negative exactly when the left factor is. -/
private theorem mul_neg_iff_right {a h : ℝ} (hh : 0 < h) : a * h < 0 ↔ a < 0 := by
  have h := mul_lt_mul_iff_left₀ hh (b := a) (c := 0)
  rwa [zero_mul] at h

/-- `I_n x` is the factor times a real that is at least one, at a rational `x`. -/
theorem besselI_eq_factor_mul (n : ℕ) (x : ℚ) :
    Numerics.besselI n x = (besselFactor n x : ℝ) *
      Numerics.hypergeometric [] [(n : ℚ) + 1] ((((x / 2) ^ 2 : ℚ)) : ℝ) := by
  rw [Numerics.besselI, besselFactor]
  push_cast
  rfl

/-- `J_n x` is the factor times `₀F₁ (; n + 1; -(x / 2) ^ 2)`, at a rational `x`. -/
theorem besselJ_eq_factor_mul (n : ℕ) (x : ℚ) :
    Numerics.besselJ n x = (besselFactor n x : ℝ) *
      Numerics.hypergeometric [] [(n : ℚ) + 1] (((-(x / 2) ^ 2 : ℚ)) : ℝ) := by
  rw [besselJ_eq_hypergeometric, besselFactor]
  push_cast
  rfl

/-- `I_n x` is not zero at a rational `x ≠ 0`. -/
theorem besselI_ne_zero (n : ℕ) {x : ℚ} (hx : x ≠ 0) : Numerics.besselI n x ≠ 0 := by
  have hseries := one_le_hypergeometric_nil_singleton n (z := (x / 2) ^ 2) (sq_nonneg _)
  rw [besselI_eq_factor_mul]
  exact mul_ne_zero (by exact_mod_cast besselFactor_ne_zero n hx) (by linarith)

/-- `I_n x` is negative exactly for a negative `x` and an odd `n`. -/
theorem besselI_neg_iff (n : ℕ) (x : ℚ) : Numerics.besselI n x < 0 ↔ x < 0 ∧ n % 2 = 1 := by
  have hseries := one_le_hypergeometric_nil_singleton n (z := (x / 2) ^ 2) (sq_nonneg _)
  rw [besselI_eq_factor_mul, mul_neg_iff_right (by linarith), ← besselFactor_neg_iff]
  exact_mod_cast Iff.rfl

/-- For `|x| ≤ 1` the argument `-(x / 2) ^ 2` of the series of `J_n` is at most a quarter in
magnitude. -/
private theorem abs_neg_sq_le {x : ℚ} (hx : |x| ≤ 1) : |-(x / 2) ^ 2| ≤ 1 / 4 := by
  rw [abs_neg, abs_pow, abs_div, abs_two]
  have h : |x| / 2 ≤ 1 / 2 := by linarith
  calc (|x| / 2) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    _ = 1 / 4 := by norm_num

/-- `J_n x` is not zero at a rational `x ≠ 0` with `|x| ≤ 1`. -/
theorem besselJ_ne_zero (n : ℕ) {x : ℚ} (hx : x ≠ 0) (hsmall : |x| ≤ 1) :
    Numerics.besselJ n x ≠ 0 := by
  have hseries := half_le_hypergeometric_nil_singleton n (abs_neg_sq_le hsmall)
  rw [besselJ_eq_factor_mul]
  exact mul_ne_zero (by exact_mod_cast besselFactor_ne_zero n hx) (by linarith)

/-- For `|x| ≤ 1`, `J_n x` is negative exactly for a negative `x` and an odd `n`. -/
theorem besselJ_neg_iff (n : ℕ) {x : ℚ} (hsmall : |x| ≤ 1) :
    Numerics.besselJ n x < 0 ↔ x < 0 ∧ n % 2 = 1 := by
  have hseries := half_le_hypergeometric_nil_singleton n (abs_neg_sq_le hsmall)
  rw [besselJ_eq_factor_mul, mul_neg_iff_right (by linarith), ← besselFactor_neg_iff]
  exact_mod_cast Iff.rfl

/-! ## The scaled function -/

/-- An enclosure of `exp (-|x|) I_n x` at the precision `precision`, at every rational `x`. -/
def besselIe (n : ℕ) (x : ℚ) (precision : Nat) : RationalInterval :=
  (expGrid (-|x|) precision).mul (besselI n x precision)

/-- **The enclosures of the scaled function converge.** At every rational `x`, the enclosures
`Enclosure.besselIe n x` contain `Numerics.besselIe n x`, and their endpoints tend to it. -/
theorem converges_besselIe (n : ℕ) (x : ℚ) :
    Converges (besselIe n x) (Numerics.besselIe n x) := by
  have h := (converges_expGrid (-|x|)).mul (converges_besselI n x)
  have hvalue : Real.exp ((-|x| : ℚ) : ℝ) * Numerics.besselI n x = Numerics.besselIe n x := by
    rw [Numerics.besselIe]
    push_cast
    rfl
  rwa [hvalue] at h

/-- `exp (-|x|) I_n x` is not zero at a rational `x ≠ 0`. -/
theorem besselIe_ne_zero (n : ℕ) {x : ℚ} (hx : x ≠ 0) : Numerics.besselIe n x ≠ 0 :=
  mul_ne_zero (Real.exp_pos _).ne' (besselI_ne_zero n hx)

/-- `exp (-|x|) I_n x` is negative exactly for a negative `x` and an odd `n`. -/
theorem besselIe_neg_iff (n : ℕ) (x : ℚ) :
    Numerics.besselIe n x < 0 ↔ x < 0 ∧ n % 2 = 1 := by
  rw [Numerics.besselIe, mul_comm, mul_neg_iff_right (Real.exp_pos _)]
  exact besselI_neg_iff n x

end FloatLib.Numerics.Enclosure
