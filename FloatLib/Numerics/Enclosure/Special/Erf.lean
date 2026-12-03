/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Approximation
public import FloatLib.Numerics.Enclosure.Constants.Proof
public import FloatLib.Numerics.Enclosure.Elementary.Taylor
public import FloatLib.Numerics.Enclosure.Rational.Sqrt
public import FloatLib.Numerics.SpecialFunctions.Erf
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Rational enclosures of the error function

`Enclosure.erf x precision` is a rational enclosure of `erf x` at a rational `x`, and the
enclosures converge to `erf x` as the precision grows (`converges_erf`). That is all that
`AlgebraicRounding.roundLimit` needs to round the function.

The error function is `∫₀ˣ exp (-t²) dt / √(π / 4)`.

* `gaussIntegral x precision` encloses the integral for `0 ≤ x`: the partial sum
  `gaussSum x n` of `∑ (-1) ^ k x ^ (2 k + 1) / (k ! (2 k + 1))`, evaluated by binary splitting
  (`Taylor.ratioSum`), within the first term left out, `gaussBound x n`
  (`abs_integral_exp_neg_sq_sub_sum_le`). `Enclosure.approximate` picks the number of terms.
* `sqrtPiQuarter precision` encloses `√(π / 4)`: Machin's enclosure of `π / 4` and its square
  root on a binary grid.
* For `1 ≤ x` and a precision below `x²` the series is not summed at all: there
  `1 - 2 ^ -precision ≤ erf x ≤ 1`, since `erfc x ≤ exp (-x²)`. The number of terms the series
  needs grows like `x²`, and this keeps a large argument cheap.

A negative argument is enclosed through `erf (-x) = -erf x`, and `Enclosure.erfc x precision`
is one minus the enclosure of `erf x` (`converges_erfc`). The enclosures of `erf` lie in
`[-1, 1]` and those of `erfc` in `[0, 2]` (`erf_bounds`, `erfc_bounds`), so a rounding of them
stays finite.
-/

@[expose] public section

namespace FloatLib.Numerics.Enclosure

open RationalInterval Filter
open scoped Topology

/-! ## The square root of `π / 4` -/

/-- Machin's enclosure at the degree for `n` bits is at most `2 ^ -n` wide. -/
private theorem piQuarter_width_le_two_pow (n : Nat) :
    ((piQuarter (Constants.piDegree n)).hi : ℝ) - (piQuarter (Constants.piDegree n)).lo ≤
      (1 / 2 : ℝ) ^ n := by
  have hwidth := (piQuarter_bounds (Constants.piDegree n)).2.2
  have hpow : (2 : ℝ) ^ n ≤ 25 ^ Constants.piDegree n := by
    have hnat : 2 ^ n ≤ 25 ^ Constants.piDegree n := by
      unfold Constants.piDegree
      calc 2 ^ n ≤ 2 ^ (4 * (n / 4 + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 16 ^ (n / 4 + 1) := by rw [pow_mul]; norm_num
        _ ≤ 25 ^ (n / 4 + 1) := Nat.pow_le_pow_left (by decide) _
        _ ≤ 25 ^ (n / 4 + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  calc ((piQuarter (Constants.piDegree n)).hi : ℝ) - (piQuarter (Constants.piDegree n)).lo
      ≤ 1 / (12 * 25 ^ Constants.piDegree n) := hwidth
    _ ≤ 1 / 2 ^ n := by
        apply one_div_le_one_div_of_le hpos
        nlinarith
    _ = (1 / 2 : ℝ) ^ n := by rw [one_div_pow]

/-- Machin's enclosures of `π / 4` converge to it. -/
theorem converges_piQuarter :
    Converges (fun n => piQuarter (Constants.piDegree n)) (Real.pi / 4) := by
  refine Converges.of_width (fun n => contains_piQuarter _) ?_
  refine squeeze_zero (fun n => ?_) piQuarter_width_le_two_pow
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have h := contains_piQuarter (Constants.piDegree n)
  linarith [h.1, h.2]

/--
An enclosure of `√(π / 4)`: the square root, on the grid of `precision + 2` bits, of Machin's
enclosure of `π / 4` at that precision. Its lower end is at least `1 / 2`.
-/
def sqrtPiQuarter (precision : Nat) : RationalInterval :=
  (piQuarter (Constants.piDegree (precision + 2))).sqrt (precision + 2)

/-- The enclosures `sqrtPiQuarter` converge to `√(π / 4)`. -/
theorem converges_sqrtPiQuarter : Converges sqrtPiQuarter (√(Real.pi / 4)) := by
  have hshift : Tendsto (fun n : Nat => n + 2) atTop atTop := tendsto_add_atTop_nat 2
  exact (converges_piQuarter.comp hshift).sqrt
    (fun n => (two_thirds_lt_piQuarter_lo _).le.trans' (by norm_num)) hshift

/-- The lower end of `sqrtPiQuarter` is positive. -/
theorem sqrtPiQuarter_lo_pos (precision : Nat) : 0 < (sqrtPiQuarter precision).lo := by
  have hlo := two_thirds_lt_piQuarter_lo (Constants.piDegree (precision + 2))
  have hnonneg : (0 : ℚ) ≤ (piQuarter (Constants.piDegree (precision + 2))).lo :=
    hlo.le.trans' (by norm_num)
  have hbounds := (sqrtPointBounds_lo_bounds hnonneg (precision + 2)).2
  have hroot : (3 / 4 : ℝ) < √((piQuarter (Constants.piDegree (precision + 2))).lo : ℝ) := by
    apply Real.lt_sqrt_of_sq_lt
    have hreal : ((2 / 3 : ℚ) : ℝ) < (piQuarter (Constants.piDegree (precision + 2))).lo := by
      exact_mod_cast hlo
    push_cast at hreal
    linarith
  have hstep : (1 : ℝ) / 2 ^ (precision + 2) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (precision + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hreal : (0 : ℝ) < ((sqrtPiQuarter precision).lo : ℝ) := by
    simp only [sqrtPiQuarter, RationalInterval.sqrt]
    linarith
  exact_mod_cast hreal

/-! ## The Gaussian integral -/

/-- The constant `1 / (2 k + 1)` of term `k` of the series of `∫₀ˣ exp (-t²) dt`. -/
def gaussConstant (k : Nat) : ℚ :=
  Kernel.Q.mk 1 (Nat.succ (Nat.mul 2 k))

/-- The ratio `-x ^ 2 / (k + 1)` of the terms `k + 1` and `k` of the series of
`∫₀ˣ exp (-t²) dt`, built from the numerator and the denominator of `x`. -/
def gaussRatio (x : ℚ) (k : Nat) : ℚ :=
  Kernel.Q.mk (Kernel.Z.negOfNat (Nat.pow (Kernel.Z.natAbs x.num) 2))
    (Nat.mul (Nat.pow x.den 2) (Nat.succ k))

/-- The first `n` terms of the series of `∫₀ˣ exp (-t²) dt`,
`∑ (-1) ^ k x ^ (2 k + 1) / (k ! (2 k + 1))`, by binary splitting. -/
def gaussSum (x : ℚ) (n : Nat) : ℚ :=
  Kernel.Q.mul x (Taylor.ratioSum gaussConstant (gaussRatio x) n)

/-- The bound `|x| ^ (2 n + 1) / (n ! (2 n + 1))` on what the first `n` terms of the series of
`∫₀ˣ exp (-t²) dt` leave out, for `0 ≤ x` (`gaussBound_def`). The body builds the numerator and
the denominator from naturals and reduces once. -/
def gaussBound (x : ℚ) (n : Nat) : ℚ :=
  Kernel.Q.mk (Int.ofNat (Nat.pow (Kernel.Z.natAbs x.num) (Nat.succ (Nat.mul 2 n))))
    (Nat.mul (Nat.pow x.den (Nat.succ (Nat.mul 2 n)))
      (Nat.mul (Kernel.factorial n) (Nat.succ (Nat.mul 2 n))))

/-- The bound on the series, in ordinary notation. -/
theorem gaussBound_def (x : ℚ) (n : Nat) :
    gaussBound x n = |x| ^ (2 * n + 1) / ((n.factorial : ℚ) * (2 * n + 1)) := by
  rw [gaussBound, Kernel.Q.mk_eq, Rat.mkRat_eq_div, Kernel.Z.natAbs_eq, Kernel.factorial_eq,
    Kernel.Q.abs_eq_natAbs_div, div_pow, div_div]
  change (((x.num.natAbs ^ (2 * n + 1) : Nat) : Int) : ℚ) /
    ((x.den ^ (2 * n + 1) * (n.factorial * (2 * n + 1)) : Nat) : ℚ) = _
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs]

/-- The constant of term `k`, in ordinary notation. -/
theorem gaussConstant_def (k : Nat) : gaussConstant k = 1 / (2 * (k : ℚ) + 1) := by
  rw [gaussConstant, Kernel.Q.mk_eq, Rat.mkRat_eq_div]
  change ((1 : Int) : ℚ) / ((2 * k + 1 : Nat) : ℚ) = _
  push_cast
  rfl

/-- The ratio of consecutive terms, in ordinary notation. -/
theorem gaussRatio_def (x : ℚ) (k : Nat) : gaussRatio x k = -x ^ 2 / ((k : ℚ) + 1) := by
  have hden : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
  rw [gaussRatio, Kernel.Q.mk_eq, Rat.mkRat_eq_div, Kernel.Z.negOfNat_eq, Kernel.Z.natAbs_eq]
  change ((-((x.num.natAbs ^ 2 : Nat) : Int) : Int) : ℚ) / ((x.den ^ 2 * (k + 1) : Nat) : ℚ) = _
  push_cast
  rw [sq_abs]
  conv_rhs => rw [← Rat.num_div_den x]
  field_simp

/-- `gaussSum x n` is the sum of the first `n` terms of the series. -/
theorem gaussSum_eq_sum (x : ℚ) (n : Nat) :
    gaussSum x n =
      ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k + 1) / ((k.factorial : ℚ) * (2 * k + 1)) := by
  rw [gaussSum, Kernel.Q.mul_eq, Taylor.ratioSum_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hprod : ∏ j ∈ Finset.range k, gaussRatio x j = (-x ^ 2) ^ k / (k.factorial : ℚ) := by
    simp only [gaussRatio_def]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    have h := Finset.prod_range_add_one_eq_factorial k
    exact_mod_cast congrArg (Nat.cast : ℕ → ℚ) h
  have hk : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
  have hf : ((k.factorial : ℚ)) ≠ 0 := by positivity
  rw [hprod, gaussConstant_def, neg_pow, ← pow_mul]
  field_simp
  ring

/-- For `0 ≤ x`, the first `n` terms of the series are within `gaussBound x n` of
`∫₀ˣ exp (-t²) dt`. -/
theorem abs_integral_sub_gaussSum_le {x : ℚ} (hx : 0 ≤ x) (n : Nat) :
    |(∫ t in (0 : ℝ)..(x : ℝ), Real.exp (-t ^ 2)) - (gaussSum x n : ℝ)| ≤ (gaussBound x n : ℝ) := by
  have hreal : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have h := abs_integral_exp_neg_sq_sub_sum_le n hreal
  rw [gaussSum_eq_sum, gaussBound_def, abs_of_nonneg hx]
  push_cast
  exact h

/-- The bounds `gaussBound x n` tend to zero. -/
theorem tendsto_gaussBound (x : ℚ) :
    Tendsto (fun n => (gaussBound x n : ℝ)) atTop (𝓝 0) := by
  have hbase := (FloorSemiring.tendsto_pow_div_factorial_atTop (((x : ℝ)) ^ 2)).const_mul |(x : ℝ)|
  rw [mul_zero] at hbase
  refine squeeze_zero_norm (fun n => ?_) hbase
  have hodd : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hden : (0 : ℝ) < (n.factorial : ℝ) * (2 * (n : ℝ) + 1) := by positivity
  have hpow : |(x : ℝ)| ^ (2 * n + 1) = |(x : ℝ)| * ((x : ℝ) ^ 2) ^ n := by
    rw [pow_succ, pow_mul, sq_abs, mul_comm]
  have hscale : |(x : ℝ)| * (((x : ℝ) ^ 2) ^ n / (n.factorial : ℝ)) *
      ((n.factorial : ℝ) * (2 * (n : ℝ) + 1)) = |(x : ℝ)| * ((x : ℝ) ^ 2) ^ n *
        (2 * (n : ℝ) + 1) := by
    field_simp
  rw [gaussBound_def]
  push_cast
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_abs, abs_of_pos hden, hpow, div_le_iff₀ hden,
    hscale]
  exact le_mul_of_one_le_right (by positivity) hodd

/--
An enclosure of `∫₀ˣ exp (-t²) dt` for `0 ≤ x`, at most `2 ^ -(precision + 1)` wide: the partial
sum of the series within its bound, at the first number of terms `2 ^ level` whose bound is at
most `2 ^ -(precision + 2)`.
-/
def gaussIntegral (x : ℚ) (precision : Nat) : RationalInterval :=
  approximate (gaussSum x) (gaussBound x) (1 / 2 ^ (precision + 2))
    (exists_bound_two_pow_le (tendsto_gaussBound x) (by positivity))

/-- For `0 ≤ x` the enclosures `gaussIntegral x` converge to `∫₀ˣ exp (-t²) dt`. -/
theorem converges_gaussIntegral {x : ℚ} (hx : 0 ≤ x) :
    Converges (gaussIntegral x) (∫ t in (0 : ℝ)..(x : ℝ), Real.exp (-t ^ 2)) := by
  refine converges_approximate (abs_integral_sub_gaussSum_le hx) ?_ _
  have hpow : Tendsto (fun n : Nat => ((1 : ℝ) / 2) ^ (n + 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 2)
  refine hpow.congr fun n => ?_
  push_cast
  rw [one_div_pow]

/-! ## The error function -/

/--
An enclosure of `erf x` for `0 ≤ x`: the quotient of `gaussIntegral x` by `sqrtPiQuarter`, cut
down to `[0, 1]`. For `1 ≤ x` and a precision of at most `⌊x²⌋` it is `[1 - 2 ^ -precision, 1]`,
and the series is not summed.
-/
def erfNonneg (x : ℚ) (precision : Nat) : RationalInterval :=
  prefixed (fun n => ⟨1 - 1 / 2 ^ n, 1⟩)
    (if 1 ≤ x then x.num.natAbs ^ 2 / x.den ^ 2 + 1 else 0)
    (fun n => ((gaussIntegral x n).divPositive (sqrtPiQuarter n)).clamp 0 1) precision

/-- An enclosure of `erf x` at the precision `precision`, at every rational `x`. -/
def erf (x : ℚ) (precision : Nat) : RationalInterval :=
  if x < 0 then (erfNonneg (-x) precision).neg else erfNonneg x precision

/-- For `1 ≤ x` and a natural `n ≤ x²`, `erf x` lies in `[1 - 2 ^ -n, 1]`. -/
private theorem contains_erf_of_le_sq {x : ℚ} (hx : 1 ≤ x) {n : Nat}
    (hn : (n : ℝ) ≤ (x : ℝ) ^ 2) :
    (⟨1 - 1 / 2 ^ n, 1⟩ : RationalInterval).Contains (Numerics.erf x) := by
  have hreal : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have htail := erfc_le_exp_neg_sq hreal
  have hexp : Real.exp (-(x : ℝ) ^ 2) ≤ (1 / 2 : ℝ) ^ n := by
    have hhalf : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
    calc Real.exp (-(x : ℝ) ^ 2) ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-1) ^ n := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le hhalf n
  constructor
  · push_cast
    rw [← one_div_pow]
    unfold erfc at htail
    linarith
  · push_cast
    exact (erf_lt_one _).le

/-- For `0 ≤ x` the enclosures `erfNonneg x` converge to `erf x`. -/
private theorem converges_erfNonneg {x : ℚ} (hx : 0 ≤ x) :
    Converges (erfNonneg x) (Numerics.erf x) := by
  have hreal : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hquotient := (converges_gaussIntegral hx).divPositive converges_sqrtPiQuarter
    sqrtPiQuarter_lo_pos
  have hvalue : (∫ t in (0 : ℝ)..(x : ℝ), Real.exp (-t ^ 2)) / √(Real.pi / 4) =
      Numerics.erf x := by
    have hfour : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [Numerics.erf, Real.sqrt_div Real.pi_pos.le, hfour]
    field_simp
  rw [hvalue] at hquotient
  refine (hquotient.clamp (by simpa using erf_nonneg hreal)
    (by simpa using (erf_lt_one (x : ℝ)).le)).prefixed fun n hn => ?_
  split at hn
  · rename_i hone
    refine contains_erf_of_le_sq hone ?_
    have hnat : n * x.den ^ 2 ≤ x.num.natAbs ^ 2 :=
      (Nat.le_div_iff_mul_le (Nat.pow_pos x.den_pos)).mp (Nat.lt_succ_iff.mp hn)
    have hden : (0 : ℝ) < (x.den : ℝ) ^ 2 := by
      have := x.den_pos
      positivity
    have hsq : (x : ℝ) ^ 2 = ((x.num.natAbs : ℝ)) ^ 2 / (x.den : ℝ) ^ 2 := by
      rw [← div_pow]
      congr 1
      have hcast : (x : ℝ) = (x.num : ℝ) / (x.den : ℝ) := Rat.cast_def x
      rw [hcast, Nat.cast_natAbs, Int.cast_abs]
      rw [abs_of_nonneg]
      exact_mod_cast Rat.num_nonneg.mpr hx
    rw [hsq, le_div_iff₀ hden]
    exact_mod_cast hnat
  · exact absurd hn (Nat.not_lt_zero n)

/-- **The enclosures of the error function converge.** At every rational `x`, the enclosures
`Enclosure.erf x` contain `erf x`, and their endpoints tend to it. -/
theorem converges_erf (x : ℚ) : Converges (erf x) (Numerics.erf x) := by
  unfold erf
  by_cases hneg : x < 0
  · simp only [hneg, ↓reduceIte]
    have h := (converges_erfNonneg (x := -x) (by linarith)).neg
    rwa [show ((-x : ℚ) : ℝ) = -(x : ℝ) by push_cast; rfl, erf_neg, neg_neg] at h
  · simp only [hneg, ↓reduceIte]
    exact converges_erfNonneg (not_lt.mp hneg)

/-- The enclosures of `erfNonneg` lie in `[0, 1]`. -/
private theorem erfNonneg_bounds (x : ℚ) (n : Nat) :
    0 ≤ (erfNonneg x n).lo ∧ (erfNonneg x n).hi ≤ 1 := by
  have hfirst : (0 : ℚ) ≤ 1 - 1 / 2 ^ n := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  unfold erfNonneg prefixed
  split_ifs <;>
    first
    | exact ⟨hfirst, le_rfl⟩
    | exact ⟨le_max_right _ _, min_le_right _ _⟩

/-- The enclosures of the error function lie in `[-1, 1]`. -/
theorem erf_bounds (x : ℚ) (n : Nat) : -1 ≤ (erf x n).lo ∧ (erf x n).hi ≤ 1 := by
  have h := erfNonneg_bounds
  unfold erf
  split
  · simp only [RationalInterval.neg]
    exact ⟨neg_le_neg (h _ n).2, by linarith [(h (-x) n).1]⟩
  · exact ⟨by linarith [(h x n).1], (h x n).2⟩

/-! ## The complementary error function -/

/-- An enclosure of `erfc x = 1 - erf x` at the precision `precision`, at every rational `x`. -/
def erfc (x : ℚ) (precision : Nat) : RationalInterval :=
  (point 1).sub (erf x precision)

/-- **The enclosures of the complementary error function converge.** -/
theorem converges_erfc (x : ℚ) : Converges (erfc x) (Numerics.erfc x) := by
  have h := (Converges.const 1).sub (converges_erf x)
  rw [Rat.cast_one] at h
  exact h

/-- The enclosures of the complementary error function lie in `[0, 2]`. -/
theorem erfc_bounds (x : ℚ) (n : Nat) : 0 ≤ (erfc x n).lo ∧ (erfc x n).hi ≤ 2 := by
  have h := erf_bounds x n
  simp only [erfc, RationalInterval.sub, RationalInterval.add_def, RationalInterval.neg, point]
  constructor <;> linarith [h.1, h.2]

end FloatLib.Numerics.Enclosure
