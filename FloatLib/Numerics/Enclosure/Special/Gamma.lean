/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Elementary.Image
public import FloatLib.Numerics.Enclosure.Rational.Hull
public import FloatLib.Numerics.SpecialFunctions.Gamma
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Rational enclosures of the logarithm of the gamma function

`Enclosure.lgamma x precision` encloses `Numerics.lgamma x = log |Γ x|`, which is Mathlib's
`Real.log (Real.Gamma x)`, at every rational `x` that is not a pole of the gamma function, and
the enclosures converge as the precision grows (`converges_lgamma`). They are at most
`11 / 2 ^ precision` wide (`lgamma_spec`).

## The method

* The recurrence `Γ (x + 1) = x Γ x` carries the argument into `[1, 2)`: `Γ x` is the rational
  `gammaFactor x` times `Γ y` for `y = gammaShift x = x - ⌊x⌋ + 1` (`gamma_eq_gammaFactor_mul`).
* For `y` in `(0, 2]` and a natural cut `N ≥ 1` of Euler's integral, `Γ y / N ^ y` lies between
  `S - r` and `S + r + (N + 1) (7 / 19) ^ N`, where `S` is a partial sum of
  `∑ (-N) ^ k / (k ! (y + k))`, the series of the lower incomplete gamma function, and `r` its
  first term left out (`contains_gammaUnitAt`). All of these are rational.
* `gammaUnit` raises the cut until that enclosure is narrow relative to its lower end
  (`gammaUnit_spec`). A cut of about the precision is enough.
* `log |Γ x| = y log N + log (|gammaFactor x| Γ y / N ^ y)`, and both logarithms come from
  `Enclosure.logInterval`.

The evaluation multiplies about `|x|` rationals for the recurrence, so it is meant for arguments
of moderate size.

## References

* NIST Digital Library of Mathematical Functions, §5.5(i) and §8.7: https://dlmf.nist.gov/8.7
-/

@[expose] public section

namespace FloatLib.Numerics.Enclosure

open Filter RationalInterval
open scoped Topology

/-! ## The series of the lower incomplete gamma function -/

/-- The constant `1 / (a + k)` of term `k` of the series `∑ (-x) ^ k / (k ! (a + k))`, for
`0 < a`, built from the numerator and the denominator of `a`. -/
def lowerGammaConstant (a : ℚ) (k : Nat) : ℚ :=
  Kernel.Q.mk (Int.ofNat a.den) (Nat.add (Kernel.Z.natAbs a.num) (Nat.mul k a.den))

/-- The ratio `-x / (k + 1)` of the terms `k + 1` and `k` of the series. -/
def lowerGammaRatio (x : ℚ) (k : Nat) : ℚ :=
  Kernel.Q.mk (Kernel.Z.neg x.num) (Nat.mul x.den (Nat.succ k))

/-- The first `n` terms of `∑ (-x) ^ k / (k ! (a + k))`, by binary splitting. -/
def lowerGammaSum (a x : ℚ) (n : Nat) : ℚ :=
  Taylor.ratioSum (lowerGammaConstant a) (lowerGammaRatio x) n

/-- The bound `|x| ^ n / (n ! (a + n))` on what the first `n` terms of the series leave out, for
`0 < a` and `0 ≤ x` (`lowerGammaBound_def`). -/
def lowerGammaBound (a x : ℚ) (n : Nat) : ℚ :=
  Kernel.Q.mk (Int.ofNat (Nat.mul (Nat.pow (Kernel.Z.natAbs x.num) n) a.den))
    (Nat.mul (Nat.mul (Nat.pow x.den n) (Kernel.factorial n))
      (Nat.add (Kernel.Z.natAbs a.num) (Nat.mul n a.den)))

/-- The constant of term `k`, in ordinary notation. -/
theorem lowerGammaConstant_def {a : ℚ} (ha : 0 < a) (k : Nat) :
    lowerGammaConstant a k = 1 / (a + k) := by
  have hnum : (0 : ℚ) < a.num := by exact_mod_cast Rat.num_pos.mpr ha
  rw [lowerGammaConstant, Kernel.Q.mk_eq, Rat.mkRat_eq_div, Kernel.Z.natAbs_eq]
  change (((a.den : ℕ) : ℤ) : ℚ) / ((a.num.natAbs + k * a.den : ℕ) : ℚ) = _
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos hnum]
  conv_rhs => rw [← Rat.num_div_den a]
  field_simp

/-- The ratio of consecutive terms, in ordinary notation. -/
theorem lowerGammaRatio_def (x : ℚ) (k : Nat) : lowerGammaRatio x k = -x / ((k : ℚ) + 1) := by
  have hden : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
  rw [lowerGammaRatio, Kernel.Q.mk_eq, Rat.mkRat_eq_div, Kernel.Z.neg_eq]
  change ((-x.num : ℤ) : ℚ) / ((x.den * (k + 1) : ℕ) : ℚ) = _
  push_cast
  conv_rhs => rw [← Rat.num_div_den x]
  field_simp

/-- The bound on the series, in ordinary notation. -/
theorem lowerGammaBound_def {a : ℚ} (ha : 0 < a) (x : ℚ) (n : Nat) :
    lowerGammaBound a x n = |x| ^ n / ((n.factorial : ℚ) * (a + n)) := by
  have hnum : (0 : ℚ) < a.num := by exact_mod_cast Rat.num_pos.mpr ha
  rw [lowerGammaBound, Kernel.Q.mk_eq, Rat.mkRat_eq_div, Kernel.Z.natAbs_eq, Kernel.Z.natAbs_eq,
    Kernel.factorial_eq, Kernel.Q.abs_eq_natAbs_div, div_pow]
  change (((x.num.natAbs ^ n * a.den : ℕ) : ℤ) : ℚ) /
    ((x.den ^ n * n.factorial * (a.num.natAbs + n * a.den) : ℕ) : ℚ) = _
  push_cast
  rw [Nat.cast_natAbs a.num, Int.cast_abs, abs_of_pos hnum, Nat.cast_natAbs x.num, Int.cast_abs]
  conv_rhs => rw [← Rat.num_div_den a]
  field_simp

/-- `lowerGammaSum a x n` is the sum of the first `n` terms of the series. -/
theorem lowerGammaSum_eq_sum {a : ℚ} (ha : 0 < a) (x : ℚ) (n : Nat) :
    lowerGammaSum a x n =
      ∑ k ∈ Finset.range n, (-x) ^ k / ((k.factorial : ℚ) * (a + k)) := by
  rw [lowerGammaSum, Taylor.ratioSum_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hprod : ∏ j ∈ Finset.range k, lowerGammaRatio x j = (-x) ^ k / (k.factorial : ℚ) := by
    simp only [lowerGammaRatio_def]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    exact_mod_cast congrArg (Nat.cast : ℕ → ℚ) (Finset.prod_range_add_one_eq_factorial k)
  have hk : a + (k : ℚ) ≠ 0 := by positivity
  have hf : (k.factorial : ℚ) ≠ 0 := by positivity
  rw [hprod, lowerGammaConstant_def ha]
  field_simp

/-- The bounds `lowerGammaBound a x n` tend to zero. -/
theorem tendsto_lowerGammaBound {a : ℚ} (ha : 0 < a) (x : ℚ) :
    Tendsto (fun n => (lowerGammaBound a x n : ℝ)) atTop (𝓝 0) := by
  have : (0 : ℝ) < a := by exact_mod_cast ha
  have hbase := (FloorSemiring.tendsto_pow_div_factorial_atTop |(x : ℝ)|).const_mul (1 / (a : ℝ))
  rw [mul_zero] at hbase
  refine squeeze_zero (fun n => ?_) (fun n => ?_) hbase
  · rw [lowerGammaBound_def ha]
    push_cast
    positivity
  · rw [lowerGammaBound_def ha]
    push_cast
    have hf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    calc |(x : ℝ)| ^ n / ((n.factorial : ℝ) * ((a : ℝ) + n))
        ≤ |(x : ℝ)| ^ n / ((n.factorial : ℝ) * (a : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) n]) hf.le)
      _ = 1 / (a : ℝ) * (|(x : ℝ)| ^ n / (n.factorial : ℝ)) := by field_simp

/-! ## Euler's integral cut at a natural number -/

/-- The bound `(N + 1) (7 / 19) ^ N` on `(N + 1) exp (-N)`, which bounds the part of Euler's
integral beyond the cut `N`. -/
def gammaTail (cut : Nat) : ℚ :=
  Kernel.Q.mk (Int.ofNat (Nat.mul (Nat.succ cut) (Nat.pow 7 cut))) (Nat.pow 19 cut)

/-- The tail bound, in ordinary notation. -/
theorem gammaTail_def (cut : Nat) : gammaTail cut = ((cut : ℚ) + 1) * (7 / 19) ^ cut := by
  rw [gammaTail, Kernel.Q.mk_eq, Rat.mkRat_eq_div]
  change ((((cut + 1) * 7 ^ cut : ℕ) : ℤ) : ℚ) / ((19 ^ cut : ℕ) : ℚ) = _
  push_cast
  rw [div_pow]
  ring

/-- The tail bound is positive. -/
theorem gammaTail_pos (cut : Nat) : 0 < gammaTail cut := by
  rw [gammaTail_def]
  positivity

/-- `(N + 1) exp (-N)` is at most `gammaTail N`. -/
theorem add_one_mul_exp_neg_le_gammaTail (cut : Nat) :
    ((cut : ℝ) + 1) * Real.exp (-(cut : ℝ)) ≤ (gammaTail cut : ℝ) := by
  rw [gammaTail_def]
  push_cast
  exact mul_le_mul_of_nonneg_left (exp_neg_natCast_le cut) (by positivity)

/--
An enclosure of `Γ y / N ^ y` for `0 < y ≤ 2` and a cut `N ≥ 1`: the partial sum of the series
of the lower incomplete gamma function within its bound, at the first number of terms
`2 ^ level` whose bound is at most `gammaTail N`, widened upward by `gammaTail N`.
-/
def gammaUnitAt (y : ℚ) (hy : 0 < y) (cut : Nat) : RationalInterval :=
  (approximate (lowerGammaSum y cut) (lowerGammaBound y cut) (gammaTail cut)
    (exists_bound_two_pow_le (tendsto_lowerGammaBound hy cut) (gammaTail_pos cut))).add
    ⟨0, gammaTail cut⟩

/-- For `0 < y ≤ 2` and a cut `N ≥ 1`, `gammaUnitAt y N` contains `Γ y / N ^ y`. -/
theorem contains_gammaUnitAt {y : ℚ} (hy : 0 < y) (hy2 : y ≤ 2) {cut : Nat} (hcut : 1 ≤ cut) :
    (gammaUnitAt y hy cut).Contains (Real.Gamma y / (cut : ℝ) ^ (y : ℝ)) := by
  have hyReal : (0 : ℝ) < y := by exact_mod_cast hy
  have hy2Real : (y : ℝ) ≤ 2 := by exact_mod_cast hy2
  have hcutReal : (1 : ℝ) ≤ cut := by exact_mod_cast hcut
  have hcut0 : (0 : ℚ) ≤ cut := Nat.cast_nonneg cut
  have hbounds : ∀ n : Nat,
      ((lowerGammaSum y cut n : ℚ) : ℝ) - (lowerGammaBound y cut n : ℚ) ≤
          Real.Gamma y / (cut : ℝ) ^ (y : ℝ) ∧
        Real.Gamma y / (cut : ℝ) ^ (y : ℝ) ≤
          (lowerGammaSum y cut n : ℚ) + (lowerGammaBound y cut n : ℚ) + (gammaTail cut : ℚ) := by
    intro n
    have h := gamma_div_rpow_bounds hyReal hy2Real hcutReal n
    have htail := add_one_mul_exp_neg_le_gammaTail cut
    rw [lowerGammaSum_eq_sum hy, lowerGammaBound_def hy, abs_of_nonneg hcut0]
    push_cast
    exact ⟨h.1, by linarith [h.2]⟩
  unfold gammaUnitAt approximate
  simp only [RationalInterval.add_def, around_def]
  constructor
  · push_cast
    simpa using (hbounds _).1
  · push_cast
    exact (hbounds _).2

/-- `gammaUnitAt y N` is at most `3 gammaTail N` wide. -/
theorem gammaUnitAt_width_le (y : ℚ) (hy : 0 < y) (cut : Nat) :
    (gammaUnitAt y hy cut).hi - (gammaUnitAt y hy cut).lo ≤ 3 * gammaTail cut := by
  have h := bound_findLeast_le (lowerGammaBound y cut) (gammaTail cut)
    (exists_bound_two_pow_le (tendsto_lowerGammaBound hy cut) (gammaTail_pos cut))
  unfold gammaUnitAt approximate
  simp only [RationalInterval.add_def, around_def]
  linarith

/-- The cut of Euler's integral at a level of the search of `gammaUnit`:
`2 ^ level * (precision + 10)`. -/
def gammaCut (precision level : Nat) : Nat :=
  2 ^ level * (precision + 10)

/-- Every cut is at least one. -/
theorem one_le_gammaCut (precision level : Nat) : 1 ≤ gammaCut precision level :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)

/--
The search of `gammaUnit` ends: at some level the enclosure `gammaUnitAt` is at most
`2 ^ -precision` times its lower end wide.
-/
theorem exists_gammaUnitAt_narrow {y : ℚ} (hy : 0 < y) (hy2 : y ≤ 2) (precision : Nat) :
    ∃ level, ((gammaUnitAt y hy (gammaCut precision level)).hi -
        (gammaUnitAt y hy (gammaCut precision level)).lo) * 2 ^ precision ≤
      (gammaUnitAt y hy (gammaCut precision level)).lo := by
  have hyReal : (0 : ℝ) < y := by exact_mod_cast hy
  have hy2Real : (y : ℝ) ≤ 2 := by exact_mod_cast hy2
  have hgamma : 0 < Real.Gamma y := Real.Gamma_pos_of_pos hyReal
  have hratio : |(7 / 19 : ℝ)| < 1 := by
    rw [abs_of_pos (by norm_num)]
    norm_num
  have hlimit : Tendsto (fun cut : Nat =>
      6 * 2 ^ precision * (((cut : ℝ) + 1) * (7 / 19 : ℝ) ^ cut) * (cut : ℝ) ^ 2) atTop (𝓝 0) := by
    have h := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 hratio).add
      (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hratio)).const_mul (6 * 2 ^ precision : ℝ)
    simp only [add_zero, mul_zero] at h
    refine h.congr fun cut => ?_
    ring
  have hindex : Tendsto (gammaCut precision) atTop atTop := by
    refine StrictMono.tendsto_atTop fun a b hab => ?_
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) hab) (by omega)
  obtain ⟨level, hlevel⟩ := ((hlimit.comp hindex).eventually (gt_mem_nhds hgamma)).exists
  refine ⟨level, ?_⟩
  have hcut := one_le_gammaCut precision level
  have hcutReal : (1 : ℝ) ≤ (gammaCut precision level : ℝ) := by exact_mod_cast hcut
  have hcontains := contains_gammaUnitAt hy hy2 hcut
  have hwidth := Rat.cast_le (K := ℝ).mpr (gammaUnitAt_width_le y hy (gammaCut precision level))
  push_cast at hwidth
  have hpow : (gammaCut precision level : ℝ) ^ (y : ℝ) ≤ (gammaCut precision level : ℝ) ^ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le hcutReal hy2Real
    rwa [Real.rpow_two] at h
  have hpowpos : 0 < (gammaCut precision level : ℝ) ^ (y : ℝ) :=
    Real.rpow_pos_of_pos (by linarith) _
  have htailEq : (gammaTail (gammaCut precision level) : ℝ) =
      ((gammaCut precision level : ℝ) + 1) * (7 / 19 : ℝ) ^ gammaCut precision level := by
    rw [gammaTail_def]
    push_cast
    ring
  have htail0 : (0 : ℝ) ≤ gammaTail (gammaCut precision level) := by
    exact_mod_cast (gammaTail_pos (gammaCut precision level)).le
  have htail : 6 * 2 ^ precision * (gammaTail (gammaCut precision level) : ℝ) ≤
      Real.Gamma y / (gammaCut precision level : ℝ) ^ (y : ℝ) := by
    rw [le_div_iff₀ hpowpos]
    have hnonneg : (0 : ℝ) ≤ 6 * 2 ^ precision * (gammaTail (gammaCut precision level) : ℝ) := by
      positivity
    calc 6 * 2 ^ precision * (gammaTail (gammaCut precision level) : ℝ) *
          (gammaCut precision level : ℝ) ^ (y : ℝ)
        ≤ 6 * 2 ^ precision * (gammaTail (gammaCut precision level) : ℝ) *
          (gammaCut precision level : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hpow hnonneg
      _ ≤ Real.Gamma y := by
          rw [htailEq]
          exact hlevel.le
  have hone : (1 : ℝ) ≤ 2 ^ precision := one_le_pow₀ (by norm_num)
  have hproduct : (gammaTail (gammaCut precision level) : ℝ) ≤
      gammaTail (gammaCut precision level) * 2 ^ precision := le_mul_of_one_le_right htail0 hone
  have hscaled := mul_le_mul_of_nonneg_right hwidth (by positivity : (0 : ℝ) ≤ 2 ^ precision)
  have hgoal : (((gammaUnitAt y hy (gammaCut precision level)).hi : ℝ) -
      (gammaUnitAt y hy (gammaCut precision level)).lo) * 2 ^ precision ≤
        (gammaUnitAt y hy (gammaCut precision level)).lo := by
    linarith [hcontains.2]
  exact_mod_cast hgoal

/--
The cut `N` and an enclosure of `Γ y / N ^ y` that is at most `2 ^ -precision` times its lower
end wide, for `0 < y ≤ 2`: `gammaUnitAt` at the first cut `gammaCut precision level` where it is
that narrow.
-/
def gammaUnit (y : ℚ) (hy : 0 < y ∧ y ≤ 2) (precision : Nat) : Nat × RationalInterval :=
  let first := gammaUnitAt y hy.1 (gammaCut precision 0)
  if (first.hi - first.lo) * 2 ^ precision ≤ first.lo then (gammaCut precision 0, first)
  else
    let level := findLeast
      (fun level => ((gammaUnitAt y hy.1 (gammaCut precision level)).hi -
          (gammaUnitAt y hy.1 (gammaCut precision level)).lo) * 2 ^ precision ≤
        (gammaUnitAt y hy.1 (gammaCut precision level)).lo)
      (exists_gammaUnitAt_narrow hy.1 hy.2 precision)
    (gammaCut precision level, gammaUnitAt y hy.1 (gammaCut precision level))

/-- What `gammaUnit` returns: a cut of the search with its enclosure, which is at most
`2 ^ -precision` times its lower end wide. -/
theorem gammaUnit_spec (y : ℚ) (hy : 0 < y ∧ y ≤ 2) (precision : Nat) :
    ∃ level, gammaUnit y hy precision =
        (gammaCut precision level, gammaUnitAt y hy.1 (gammaCut precision level)) ∧
      ((gammaUnitAt y hy.1 (gammaCut precision level)).hi -
          (gammaUnitAt y hy.1 (gammaCut precision level)).lo) * 2 ^ precision ≤
        (gammaUnitAt y hy.1 (gammaCut precision level)).lo := by
  unfold gammaUnit
  dsimp only
  split_ifs with hfirst
  · exact ⟨0, rfl, hfirst⟩
  · have h := Nat.find_spec (exists_gammaUnitAt_narrow hy.1 hy.2 precision)
    rw [← findLeast_eq_find] at h
    exact ⟨_, rfl, h⟩

/-! ## The recurrence -/

/-- The step `tail ↦ (x + j) tail` of the product `x (x + 1) ⋯`, from the numerator and the
denominator of `x`. -/
def risingStep (x : ℚ) (j : Nat) : Taylor.Block :=
  ⟨0, Kernel.Z.add x.num (Int.ofNat (Nat.mul j x.den)), x.den, x.den_pos⟩

/-- A step of the product multiplies the tail by `x + j`. -/
theorem eval_risingStep (x : ℚ) (j : Nat) (tail : ℚ) :
    (risingStep x j).eval tail = (x + j) * tail := by
  have hden : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  simp only [risingStep, Taylor.Block.eval, Kernel.Z.add_eq]
  change (((0 : ℤ) : ℚ) + ((x.num + ((j * x.den : ℕ) : ℤ) : ℤ) : ℚ) * tail) / (x.den : ℚ) = _
  push_cast
  conv_rhs => rw [← Rat.num_div_den x]
  field_simp
  ring

/-- The product `x (x + 1) ⋯ (x + m - 1)`, by binary splitting. -/
def risingProduct (x : ℚ) (m : Nat) : ℚ :=
  Taylor.blockProduct (risingStep x) m

/-- `risingProduct x m` is the product of `x + j` for `j < m`. -/
theorem risingProduct_def (x : ℚ) (m : Nat) :
    risingProduct x m = ∏ j ∈ Finset.range m, (x + (j : ℚ)) :=
  Taylor.blockProduct_eq_prod (risingStep x) (fun _ => 0) (fun j => x + (j : ℚ))
    (fun j tail => by rw [eval_risingStep, zero_add]) m

/-- The argument carried into `[1, 2)` by the recurrence: `x - ⌊x⌋ + 1`. -/
def gammaShift (x : ℚ) : ℚ :=
  x - ⌊x⌋ + 1

/-- `gammaShift x` lies in `[1, 2)`. -/
theorem gammaShift_bounds (x : ℚ) : 1 ≤ gammaShift x ∧ gammaShift x < 2 :=
  ⟨by linarith [Int.floor_le x, gammaShift.eq_1 x],
    by linarith [Int.lt_floor_add_one x, gammaShift.eq_1 x]⟩

/-- `gammaShift x` is positive and at most two. -/
theorem gammaShift_mem (x : ℚ) : 0 < gammaShift x ∧ gammaShift x ≤ 2 :=
  ⟨by linarith [(gammaShift_bounds x).1], (gammaShift_bounds x).2.le⟩

/--
The rational `Γ x / Γ (gammaShift x)` at an `x` that is not a pole: the product
`y (y + 1) ⋯ (x - 1)` for `1 ≤ x` and `y = gammaShift x`, and the inverse of
`x (x + 1) ⋯ (y - 1)` for `x < 1`.
-/
def gammaFactor (x : ℚ) : ℚ :=
  if x < 1 then (risingProduct x (1 - ⌊x⌋).toNat)⁻¹
  else risingProduct (gammaShift x) (⌊x⌋ - 1).toNat

/--
**The recurrence carries the argument into `[1, 2)`.** At a rational `x` that is not zero or a
negative integer, `Γ x = gammaFactor x * Γ (gammaShift x)`, and the factor is not zero.
-/
theorem gamma_eq_gammaFactor_mul {x : ℚ} (hx : ∀ m : ℕ, x ≠ -(m : ℚ)) :
    Real.Gamma x = gammaFactor x * Real.Gamma (gammaShift x) ∧ gammaFactor x ≠ 0 := by
  unfold gammaFactor
  split_ifs with hlt
  · have hfloor : ⌊x⌋ ≤ 0 := by
      have h : (⌊x⌋ : ℚ) < 1 := lt_of_le_of_lt (Int.floor_le x) hlt
      have hint : ⌊x⌋ < 1 := by exact_mod_cast h
      omega
    have hcount : (((1 - ⌊x⌋).toNat : ℕ) : ℤ) = 1 - ⌊x⌋ := Int.toNat_of_nonneg (by omega)
    have hshift : (gammaShift x : ℝ) = (x : ℝ) + ((1 - ⌊x⌋).toNat : ℕ) := by
      have h : (((1 - ⌊x⌋).toNat : ℕ) : ℝ) = 1 - (⌊x⌋ : ℝ) := by exact_mod_cast hcount
      rw [h, gammaShift]
      push_cast
      ring
    have hfactors : ∀ j < (1 - ⌊x⌋).toNat, (x : ℝ) + (j : ℝ) ≠ 0 := fun j _ h =>
      hx j (by exact_mod_cast eq_neg_of_add_eq_zero_left h)
    have hrational : ∏ j ∈ Finset.range (1 - ⌊x⌋).toNat, (x + (j : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ h => hx j (eq_neg_of_add_eq_zero_left h)
    have hproduct : ∏ j ∈ Finset.range (1 - ⌊x⌋).toNat, ((x : ℝ) + (j : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => hfactors j (Finset.mem_range.mp hj)
    rw [risingProduct_def]
    refine ⟨?_, inv_ne_zero hrational⟩
    push_cast
    rw [hshift, gamma_add_natCast _ hfactors]
    field_simp
  · have hone : 1 ≤ x := not_lt.mp hlt
    have hfloor : 1 ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hone)
    have hcount : (((⌊x⌋ - 1).toNat : ℕ) : ℤ) = ⌊x⌋ - 1 := Int.toNat_of_nonneg (by omega)
    have hshift : (x : ℝ) = (gammaShift x : ℝ) + ((⌊x⌋ - 1).toNat : ℕ) := by
      have h : (((⌊x⌋ - 1).toNat : ℕ) : ℝ) = (⌊x⌋ : ℝ) - 1 := by exact_mod_cast hcount
      rw [h, gammaShift]
      push_cast
      ring
    have hbase : (1 : ℝ) ≤ gammaShift x := by exact_mod_cast (gammaShift_bounds x).1
    have hfactors : ∀ j < (⌊x⌋ - 1).toNat, (gammaShift x : ℝ) + (j : ℝ) ≠ 0 := fun j _ => by
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hrational : ∏ j ∈ Finset.range (⌊x⌋ - 1).toNat, (gammaShift x + (j : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => by
        linarith [(gammaShift_bounds x).1, Nat.cast_nonneg (α := ℚ) j]
    rw [risingProduct_def]
    refine ⟨?_, hrational⟩
    push_cast
    conv_lhs => rw [hshift]
    exact gamma_add_natCast _ hfactors

/-! ## The logarithm of the gamma function -/

/--
An enclosure of `log |Γ x|` at the precision `precision`, at every rational `x` that is not zero
or a negative integer: `y log N` plus the logarithm of `|gammaFactor x|` times the enclosure of
`Γ y / N ^ y`, for `y = gammaShift x` and the cut `N` of `gammaUnit`.
-/
def lgamma (x : ℚ) (precision : Nat) : RationalInterval :=
  let search := gammaUnit (gammaShift x) (gammaShift_mem x) precision
  ((logInterval (point (search.1 : ℚ)) precision).scale (gammaShift x)).add
    (logInterval ((search.2.scaleNonnegative |gammaFactor x|).relativeHull (precision + 2))
      precision)

/-- The logarithms of the ends of an enclosure that is narrow relative to its lower end, and
then rounded outward by a relative `e / 2`, differ by at most `5 e`. -/
private theorem log_sub_log_le_of_narrow {a b lower upper e : ℝ} (ha : 0 < a) (he : 0 < e)
    (he1 : e ≤ 1) (hwidth : b - a ≤ a * e) (hlower : a - a * e / 2 ≤ lower)
    (hhalf : a / 2 ≤ lower) (hupper : upper ≤ b + b * e / 2) (hle : lower ≤ upper) :
    Real.log upper - Real.log lower ≤ 5 * e := by
  have hlowerPos : 0 < lower := by linarith
  have hupperPos : 0 < upper := by linarith
  rw [← Real.log_div hupperPos.ne' hlowerPos.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hupperPos hlowerPos)).trans ?_
  rw [div_sub_one hlowerPos.ne', div_le_iff₀ hlowerPos]
  have hb : b ≤ 2 * a := by nlinarith
  have hbe : b * e ≤ 2 * a * e := mul_le_mul_of_nonneg_right hb he.le
  have hscale : 5 * e * (a / 2) ≤ 5 * e * lower := mul_le_mul_of_nonneg_left hhalf (by positivity)
  nlinarith

/-- The logarithm of a positive rational from `logInterval` at the point: it is contained, and
the enclosure is at most `2 / 2 ^ precision` wide. -/
private theorem logInterval_point_spec {q : ℚ} (hq : 0 < q) (precision : Nat) :
    (logInterval (point q) precision).Contains (Real.log q) ∧
      ((logInterval (point q) precision).hi : ℝ) - (logInterval (point q) precision).lo ≤
        2 / 2 ^ precision := by
  have hbounds := logInterval_bounds (interval := point q) hq hq precision
  refine ⟨contains_logInterval (interval := point q) hq (contains_point q) precision, ?_⟩
  have hlower : Real.log q - 1 / 2 ^ precision ≤ (logInterval (point q) precision).lo :=
    hbounds.1
  have hupper : ((logInterval (point q) precision).hi : ℝ) ≤ Real.log q + 1 / 2 ^ precision :=
    hbounds.2
  have hsum : (2 : ℝ) / 2 ^ precision = 1 / 2 ^ precision + 1 / 2 ^ precision := by ring
  linarith

/-- The logarithm of `factor` times a real known by an enclosure that is at most
`2 ^ -precision` times its positive lower end wide: `logInterval` of the scaled enclosure,
rounded outward to `precision + 2` bits, contains it and is at most `7 / 2 ^ precision` wide. -/
private theorem logInterval_hull_spec {unit : RationalInterval} {factor : ℚ} {g : ℝ}
    (precision : Nat) (hfactor : 0 < factor) (hlo : 0 < unit.lo) (hg : unit.Contains g)
    (hnarrow : (unit.hi - unit.lo) * 2 ^ precision ≤ unit.lo) :
    (logInterval ((unit.scaleNonnegative factor).relativeHull (precision + 2))
        precision).Contains (Real.log (factor * g)) ∧
      ((logInterval ((unit.scaleNonnegative factor).relativeHull (precision + 2))
          precision).hi : ℝ) -
        (logInterval ((unit.scaleNonnegative factor).relativeHull (precision + 2))
          precision).lo ≤ 7 / 2 ^ precision := by
  have hscaled := contains_scaleNonnegative hg hfactor.le
  have hscaledLo : 0 < (unit.scaleNonnegative factor).lo := by
    rw [scaleNonnegative_def]
    exact mul_pos hfactor hlo
  have hscaledHi : 0 < (unit.scaleNonnegative factor).hi := hscaledLo.trans_le (lo_le_hi hscaled)
  have hhull := contains_relativeHull hscaled (precision + 2)
  have hhalf := half_le_relativeHull_lo hscaledLo (show 2 ≤ precision + 2 by omega)
  have hhullLo : 0 < ((unit.scaleNonnegative factor).relativeHull (precision + 2)).lo := by
    linarith
  have hhullHi : 0 < ((unit.scaleNonnegative factor).relativeHull (precision + 2)).hi :=
    hhullLo.trans_le (lo_le_hi hhull)
  refine ⟨contains_logInterval hhullLo hhull precision, ?_⟩
  have hbounds := logInterval_bounds hhullLo hhullHi precision
  have hpow : (0 : ℝ) < 2 ^ precision := by positivity
  have he : (0 : ℝ) < 1 / 2 ^ precision := by positivity
  have he1 : (1 : ℝ) / 2 ^ precision ≤ 1 := by
    rw [div_le_one hpow]
    exact one_le_pow₀ (by norm_num)
  have hstep : ∀ t : ℝ, 2 * t / 2 ^ (precision + 2) = t * (1 / 2 ^ precision) / 2 := by
    intro t
    rw [pow_add]
    field_simp
  have hloReal : (0 : ℝ) < (unit.scaleNonnegative factor).lo := by exact_mod_cast hscaledLo
  have hlower : ((unit.scaleNonnegative factor).lo : ℝ) -
      (unit.scaleNonnegative factor).lo * (1 / 2 ^ precision) / 2 ≤
        ((unit.scaleNonnegative factor).relativeHull (precision + 2)).lo := by
    have h := Rat.cast_le (K := ℝ).mpr
      (Interval.sub_le_roundDownRel (precision + 2) (unit.scaleNonnegative factor).lo)
    rw [abs_of_pos hscaledLo] at h
    push_cast at h
    rw [hstep] at h
    exact h
  have hupper : (((unit.scaleNonnegative factor).relativeHull (precision + 2)).hi : ℝ) ≤
      (unit.scaleNonnegative factor).hi +
        (unit.scaleNonnegative factor).hi * (1 / 2 ^ precision) / 2 := by
    have h := Rat.cast_le (K := ℝ).mpr
      (Interval.roundUpRel_le_add (precision + 2) (unit.scaleNonnegative factor).hi)
    rw [abs_of_pos hscaledHi] at h
    push_cast at h
    rw [hstep] at h
    exact h
  have hhalfReal : ((unit.scaleNonnegative factor).lo : ℝ) / 2 ≤
      ((unit.scaleNonnegative factor).relativeHull (precision + 2)).lo := by
    have h := Rat.cast_le (K := ℝ).mpr hhalf
    push_cast at h
    exact h
  have hwidth : ((unit.scaleNonnegative factor).hi : ℝ) - (unit.scaleNonnegative factor).lo ≤
      (unit.scaleNonnegative factor).lo * (1 / 2 ^ precision) := by
    have h := Rat.cast_le (K := ℝ).mpr hnarrow
    push_cast at h
    have hfactorReal : (0 : ℝ) ≤ factor := by exact_mod_cast hfactor.le
    have hunit : (unit.hi : ℝ) - unit.lo ≤ unit.lo * (1 / 2 ^ precision) := by
      rw [mul_one_div, le_div_iff₀ hpow]
      exact h
    have hproduct := mul_le_mul_of_nonneg_left hunit hfactorReal
    simp only [scaleNonnegative_def, RationalInterval.lo, RationalInterval.hi]
    push_cast
    linarith
  have hlog := log_sub_log_le_of_narrow hloReal he he1 hwidth hlower hhalfReal hupper
    (hhull.1.trans hhull.2)
  have hsum : (5 : ℝ) * (1 / 2 ^ precision) + 2 * (1 / 2 ^ precision) = 7 / 2 ^ precision := by
    ring
  linarith [hbounds.1, hbounds.2]

/--
**The enclosures of `log |Γ x|` are sound and narrow.** At a rational `x` that is not zero or a
negative integer, `Enclosure.lgamma x precision` contains `Numerics.lgamma x`, and it is at most
`11 / 2 ^ precision` wide.
-/
theorem lgamma_spec {x : ℚ} (hx : ∀ m : ℕ, x ≠ -(m : ℚ)) (precision : Nat) :
    (lgamma x precision).Contains (Numerics.lgamma x) ∧
      ((lgamma x precision).hi : ℝ) - (lgamma x precision).lo ≤ 11 / 2 ^ precision := by
  obtain ⟨hfactor, hne⟩ := gamma_eq_gammaFactor_mul hx
  have hmem := gammaShift_mem x
  obtain ⟨level, hsearch, hnarrow⟩ := gammaUnit_spec (gammaShift x) hmem precision
  have hcut := one_le_gammaCut precision level
  have hcutReal : (1 : ℝ) ≤ (gammaCut precision level : ℝ) := by exact_mod_cast hcut
  have hcutPos : (0 : ℚ) < (gammaCut precision level : ℚ) := by exact_mod_cast hcut
  have hcontains := contains_gammaUnitAt hmem.1 hmem.2 hcut
  have hyReal : (0 : ℝ) < gammaShift x := by exact_mod_cast hmem.1
  have hgamma : 0 < Real.Gamma (gammaShift x) := Real.Gamma_pos_of_pos hyReal
  have hpower : 0 < (gammaCut precision level : ℝ) ^ (gammaShift x : ℝ) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hquotient : 0 < Real.Gamma (gammaShift x) /
      (gammaCut precision level : ℝ) ^ (gammaShift x : ℝ) := div_pos hgamma hpower
  have hnarrowReal := Rat.cast_le (K := ℝ).mpr hnarrow
  push_cast at hnarrowReal
  have hpow : (0 : ℝ) < 2 ^ precision := by positivity
  have hlo : (0 : ℝ) < (gammaUnitAt (gammaShift x) hmem.1 (gammaCut precision level)).lo := by
    by_contra hnonpos
    have hhi := hquotient.trans_le hcontains.2
    nlinarith [not_lt.mp hnonpos]
  have hloRat : 0 < (gammaUnitAt (gammaShift x) hmem.1 (gammaCut precision level)).lo := by
    exact_mod_cast hlo
  have hscale : (0 : ℚ) < |gammaFactor x| := abs_pos.mpr hne
  have hscaleReal : (0 : ℝ) < |(gammaFactor x : ℝ)| := by exact_mod_cast hscale
  obtain ⟨hcutContains, hcutWidth⟩ := logInterval_point_spec hcutPos precision
  obtain ⟨hunitContains, hunitWidth⟩ :=
    logInterval_hull_spec precision hscale hloRat hcontains hnarrow
  have hvalue : (gammaShift x : ℝ) * Real.log ((gammaCut precision level : ℚ) : ℝ) +
      Real.log ((|gammaFactor x| : ℚ) * (Real.Gamma (gammaShift x) /
        (gammaCut precision level : ℝ) ^ (gammaShift x : ℝ))) = Numerics.lgamma x := by
    rw [Numerics.lgamma, ← Real.log_abs (Real.Gamma x), hfactor, abs_mul, abs_of_pos hgamma,
      Real.log_mul hscaleReal.ne' hgamma.ne']
    push_cast
    rw [Real.log_mul hscaleReal.ne' hquotient.ne', Real.log_div hgamma.ne' hpower.ne',
      Real.log_rpow (by linarith)]
    ring
  have hdef : lgamma x precision =
      ((logInterval (point (gammaCut precision level : ℚ)) precision).scale (gammaShift x)).add
        (logInterval (((gammaUnitAt (gammaShift x) hmem.1
          (gammaCut precision level)).scaleNonnegative |gammaFactor x|).relativeHull
            (precision + 2)) precision) := by
    simp only [lgamma, hsearch]
  rw [hdef]
  constructor
  · rw [← hvalue]
    exact contains_add (contains_scale hcutContains (gammaShift x)) hunitContains
  · have hshift2 : (gammaShift x : ℝ) ≤ 2 := by exact_mod_cast hmem.2
    have hnonneg : (0 : ℝ) ≤ (logInterval (point (gammaCut precision level : ℚ)) precision).hi -
        (logInterval (point (gammaCut precision level : ℚ)) precision).lo :=
      sub_nonneg.mpr (hcutContains.1.trans hcutContains.2)
    have hproduct := mul_le_mul hshift2 hcutWidth hnonneg (by norm_num)
    have hends : ∀ left right : RationalInterval,
        ((left.scale (gammaShift x)).add right).hi = gammaShift x * left.hi + right.hi ∧
          ((left.scale (gammaShift x)).add right).lo = gammaShift x * left.lo + right.lo := by
      intro left right
      simp only [scale, hmem.1.le, ↓reduceIte, scaleNonnegative_def, RationalInterval.add_def,
        and_self]
    rw [(hends _ _).1, (hends _ _).2]
    push_cast
    have hsum : (2 : ℝ) * (2 / 2 ^ precision) + 7 / 2 ^ precision = 11 / 2 ^ precision := by
      ring
    linarith

/-- **The enclosures of `log |Γ x|` converge.** At every rational `x` that is not zero or a
negative integer, the enclosures `Enclosure.lgamma x` contain `Numerics.lgamma x`, and their
endpoints tend to it. -/
theorem converges_lgamma {x : ℚ} (hx : ∀ m : ℕ, x ≠ -(m : ℚ)) :
    Converges (lgamma x) (Numerics.lgamma x) :=
  converges_of_width_le 11 (lgamma_spec hx)

end FloatLib.Numerics.Enclosure
