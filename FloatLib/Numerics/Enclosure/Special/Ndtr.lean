/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Special.Erfcx
public import FloatLib.Numerics.Enclosure.Special.Hypergeometric
public import FloatLib.Numerics.SpecialFunctions.ErfSeries
public import FloatLib.Numerics.SpecialFunctions.Ndtr

/-!
# Enclosures of the normal distribution function

`Enclosure.ndtr x` are rational enclosures of `Numerics.ndtr x = (1 + erf (x / √2)) / 2` at a
rational `x`, and they converge to it (`converges_ndtr`).

The argument `x / √2` of the error function is not rational, but its square is, and
`erf y = 2 / √π * y * ₁F₁ (1 / 2; 3 / 2; -y²)`. So `erf (x / √2)` is the series
`₁F₁ (1 / 2; 3 / 2; -x² / 2)` of the series family (`gaussSeries`) times `x` and the constant
`√(1 / 2) / √(π / 4)`, a composition of convergent enclosures (`erfScaled`). The rest is a sum
and a scaling, cut to `[0, 1]`.

In the tails the series is not summed at the first indices. For `|x| ≥ 2` and an index `n`
with `128 (n + 1) ≤ x²` the enclosure is `[0, 2 ^ -(n + 1)]` for `x < 0` and
`[1 - 2 ^ -(n + 1), 1]` for `x > 0`, from the bound `ndtr x ≤ exp (-x² / 2) / 2` of the lower
tail, `x ≤ -2`, and its mirror image: no exponential is evaluated there, and it is what
decides a result that underflows. Where the asymptotic expansion of `erfc` reaches, at the
other indices below `5 ⌊x² / 2⌋ / 4 - 6`, the enclosure is
`ndtr x = s / (-2 x) * (√(1 / 2) / √(π / 4)) / exp (x² / 2)` for `x < 0`, with `s` between two
partial sums of the expansion, and one minus that at `-x` for `x > 0` (`ndtrLower`). It keeps
its relative precision however small the result is, and its exponential has at most about
`93 (n + 1)` bits. The bound of the tail also covers the indices with `2 n ≤ x²` that the
expansion does not reach.
-/

@[expose] public section

namespace FloatLib.Numerics.Enclosure

open Filter RationalInterval
open scoped Topology

/-- Enclosures of `√(1 / 2)`. -/
def sqrtHalf (n : ℕ) : RationalInterval :=
  (point (1 / 2)).sqrt (n + 2)

/-- The enclosures of `√(1 / 2)` converge. -/
theorem converges_sqrtHalf : Converges sqrtHalf (√(1 / 2 : ℝ)) := by
  have h := (Converges.const (1 / 2)).sqrt (fun _ => by simp [point])
    (precision := fun n => n + 2) (tendsto_add_atTop_nat 2)
  have hcast : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
  rw [hcast] at h
  exact h

/-- The term ratios of `₁F₁ (1 / 2; 3 / 2; w)` are at most `|w| / (k + 1)` in magnitude. -/
theorem abs_hypergeometricRatio_half_le (w : ℚ) (k : ℕ) :
    |hypergeometricRatio [1 / 2] [3 / 2] w k| ≤ |w| / ((k : ℚ) + 1) := by
  have hk : (0 : ℚ) < (k : ℚ) + 1 := by positivity
  have hupper : (0 : ℚ) < 1 / 2 + (k : ℚ) := by positivity
  have hlower : (0 : ℚ) < 3 / 2 + (k : ℚ) := by positivity
  rw [hypergeometricRatio_def]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [abs_div, abs_mul, abs_of_pos hupper, abs_of_pos (mul_pos hk hlower),
    div_le_div_iff₀ (mul_pos hk hlower) hk]
  nlinarith [abs_nonneg w, mul_nonneg (abs_nonneg w) hk.le]

/-- The series `₁F₁ (1 / 2; 3 / 2; w) = ∑ w ^ k / (k ! (2 k + 1))`, as a series with rational term
ratios, which are at most `1 / 2` from the index `⌈2 |w|⌉` on. -/
def gaussSeries (w : ℚ) : RatioSeries :=
  RatioSeries.ofFactorialDecay (hypergeometricRatio [1 / 2] [3 / 2] w) |w|
    (abs_hypergeometricRatio_half_le w)

/-- The enclosures of `gaussSeries w` converge to `₁F₁ (1 / 2; 3 / 2; w)`. -/
theorem converges_gaussSeries (w : ℚ) :
    Converges (gaussSeries w).enclosure (Numerics.hypergeometric [1 / 2] [3 / 2] w) := by
  refine converges_hypergeometric (by simp) (fun q hq m h => ?_) w rfl
  rw [List.mem_singleton] at hq
  subst hq
  linarith [Nat.cast_nonneg (α := ℚ) m]

/-- Enclosures of `erf (x / √2)` at a rational `x`: the series `₁F₁ (1 / 2; 3 / 2; -x² / 2)`
times `x` and the constant `√(1 / 2) / √(π / 4)`. -/
def erfScaled (x : ℚ) (n : ℕ) : RationalInterval :=
  (((gaussSeries (-(x ^ 2 / 2))).enclosure n).scale x).mul
    ((sqrtHalf n).divPositive (sqrtPiQuarter n))

/-- The enclosures of `erf (x / √2)` converge. -/
theorem converges_erfScaled (x : ℚ) : Converges (erfScaled x) (Numerics.erf ((x : ℝ) / √2)) := by
  have hseries := (converges_gaussSeries (-(x ^ 2 / 2))).scale x
  have hconstant := converges_sqrtHalf.divPositive converges_sqrtPiQuarter sqrtPiQuarter_lo_pos
  have hproduct := hseries.mul hconstant
  have htwo : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr two_pos
  have hpi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsquare : ((x : ℝ) / √2) ^ 2 = ((x ^ 2 / 2 : ℚ) : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    push_cast
    rfl
  have hfour : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hhalf : √(1 / 2 : ℝ) = 1 / √2 := by
    rw [one_div, Real.sqrt_inv, one_div]
  have hvalue : (x : ℝ) * Numerics.hypergeometric [1 / 2] [3 / 2] ((-(x ^ 2 / 2) : ℚ) : ℝ) *
      (√(1 / 2 : ℝ) / √(Real.pi / 4)) = Numerics.erf ((x : ℝ) / √2) := by
    rw [Numerics.erf_eq_hypergeometric hsquare, hhalf, Real.sqrt_div Real.pi_pos.le, hfour]
    field_simp
  rw [hvalue] at hproduct
  exact hproduct

/-- The number of leading enclosures of `ndtr x` that come from the bound of the tail:
`⌊x² / 2⌋ + 1` for `|x| ≥ 2`, and none otherwise. -/
def ndtrTail (x : ℚ) : ℕ :=
  if 2 ≤ |x| then x.num.natAbs ^ 2 / (2 * x.den ^ 2) + 1 else 0

/-- An index below `ndtrTail x` has `2 n ≤ x²`, and `|x| ≥ 2`. -/
theorem two_mul_le_sq_of_lt_ndtrTail {x : ℚ} {n : ℕ} (hn : n < ndtrTail x) :
    2 ≤ |x| ∧ 2 * (n : ℝ) ≤ (x : ℝ) ^ 2 := by
  unfold ndtrTail at hn
  split at hn
  · rename_i hlarge
    refine ⟨hlarge, ?_⟩
    have hnat : n * (2 * x.den ^ 2) ≤ x.num.natAbs ^ 2 :=
      (Nat.le_div_iff_mul_le (by have := x.den_pos; positivity)).mp (Nat.lt_succ_iff.mp hn)
    have hden : (0 : ℝ) < (x.den : ℝ) ^ 2 := by
      have := x.den_pos
      positivity
    have hsq : (x : ℝ) ^ 2 = ((x.num.natAbs : ℝ)) ^ 2 / (x.den : ℝ) ^ 2 := by
      have hcast : (x : ℝ) = (x.num : ℝ) / (x.den : ℝ) := Rat.cast_def x
      rw [hcast, div_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
    have hreal : (n : ℝ) * (2 * (x.den : ℝ) ^ 2) ≤ (x.num.natAbs : ℝ) ^ 2 := by
      exact_mod_cast hnat
    rw [hsq, le_div_iff₀ hden]
    linarith
  · exact absurd hn (Nat.not_lt_zero n)

/-- The number of leading enclosures of `ndtr x` that the asymptotic expansion of `erfc` can
give: `5 ⌊x² / 2⌋ / 4 - 6`, since its least term is about `exp (-x² / 2)`. -/
def ndtrExpansion (x : ℚ) : ℕ :=
  5 * (x.num.natAbs ^ 2 / (2 * x.den ^ 2)) / 4 - 6

/-- Only a nonzero argument has an enclosure from the expansion. -/
theorem ne_zero_of_lt_ndtrExpansion {x : ℚ} {n : ℕ} (hn : n < ndtrExpansion x) : x ≠ 0 := by
  rintro rfl
  simp [ndtrExpansion] at hn

/-- An enclosure of `ndtr x` for `x < 0` from the asymptotic expansion of `erfc`:
`s / (-2 x) * (√(1 / 2) / √(π / 4)) / exp (x² / 2)` with `s` between an even number of terms of
the expansion at `z = 2 / x²` and the sum with one more, cut to `[0, 1]`. -/
def ndtrLower (x : ℚ) (n : ℕ) : RationalInterval :=
  let sums := erfcxScan (2 / x ^ 2) (1 / 2 ^ (n + 4))
    (x.num.natAbs ^ 2 / (2 * x.den ^ 2) / 2 + 1) 0 (0, 1)
  let exponential := expGrid (x ^ 2 / 2) (n + 4)
  (((⟨sums.1 / (-2 * x), (sums.1 + sums.2) / (-2 * x)⟩ : RationalInterval).mul
      ((sqrtHalf (n + 4)).divPositive (sqrtPiQuarter (n + 4)))).divPositive
    ⟨max exponential.lo 1, exponential.hi⟩).clamp 0 1

/-- For `x < 0`, the enclosures of the expansion contain `ndtr x`. -/
theorem contains_ndtrLower {x : ℚ} (hx : x < 0) (n : ℕ) :
    (ndtrLower x n).Contains (Numerics.ndtr x) := by
  have hreal : (x : ℝ) < 0 := by exact_mod_cast hx
  have htwo : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr two_pos
  have : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hy : 0 < -(x : ℝ) / √2 := div_pos (by linarith) htwo
  have hsquare : (-(x : ℝ) / √2) ^ 2 = (x : ℝ) ^ 2 / 2 := by
    rw [div_pow, neg_sq, Real.sq_sqrt (by norm_num)]
  have hz : ((2 / x ^ 2 : ℚ) : ℝ) = 1 / (-(x : ℝ) / √2) ^ 2 := by
    rw [hsquare]
    push_cast
    field_simp
  have hbounds := erfcxScan_bounds hy hz (1 / 2 ^ (n + 4))
    (x.num.natAbs ^ 2 / (2 * x.den ^ 2) / 2 + 1)
  have hdenominator : (0 : ℝ) < -2 * (x : ℝ) := by linarith
  have hnumerator : (⟨(erfcxScan (2 / x ^ 2) (1 / 2 ^ (n + 4))
      (x.num.natAbs ^ 2 / (2 * x.den ^ 2) / 2 + 1) 0 (0, 1)).1 / (-2 * x),
      ((erfcxScan (2 / x ^ 2) (1 / 2 ^ (n + 4))
        (x.num.natAbs ^ 2 / (2 * x.den ^ 2) / 2 + 1) 0 (0, 1)).1 +
        (erfcxScan (2 / x ^ 2) (1 / 2 ^ (n + 4))
          (x.num.natAbs ^ 2 / (2 * x.den ^ 2) / 2 + 1) 0 (0, 1)).2) / (-2 * x)⟩ :
        RationalInterval).Contains
      (√Real.pi * (-(x : ℝ) / √2) * Numerics.erfcx (-(x : ℝ) / √2) / (-2 * (x : ℝ))) := by
    constructor
    · push_cast
      exact div_le_div_of_nonneg_right hbounds.1 hdenominator.le
    · push_cast
      exact div_le_div_of_nonneg_right hbounds.2 hdenominator.le
  have hconstant := contains_divPositive (converges_sqrtHalf.contains (n + 4))
    (converges_sqrtPiQuarter.contains (n + 4)) (sqrtPiQuarter_lo_pos (n + 4))
  have hgrid := (converges_expGrid (x ^ 2 / 2)).contains (n + 4)
  have hcast : ((x ^ 2 / 2 : ℚ) : ℝ) = (x : ℝ) ^ 2 / 2 := by push_cast; rfl
  rw [hcast] at hgrid
  have hexponential : (⟨max (expGrid (x ^ 2 / 2) (n + 4)).lo 1,
      (expGrid (x ^ 2 / 2) (n + 4)).hi⟩ : RationalInterval).Contains
      (Real.exp ((x : ℝ) ^ 2 / 2)) := by
    constructor
    · push_cast
      exact max_le hgrid.1 (Real.one_le_exp (by positivity))
    · exact hgrid.2
  have h := contains_divPositive (contains_mul hnumerator hconstant) hexponential
    (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hvalue : √Real.pi * (-(x : ℝ) / √2) * Numerics.erfcx (-(x : ℝ) / √2) / (-2 * (x : ℝ)) *
      (√(1 / 2 : ℝ) / √(Real.pi / 4)) / Real.exp ((x : ℝ) ^ 2 / 2) = Numerics.ndtr x := by
    have hfour : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hhalf : √(1 / 2 : ℝ) = 1 / √2 := by
      rw [one_div, Real.sqrt_inv, one_div]
    have hroot : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hx0 : (x : ℝ) ≠ 0 := hreal.ne
    have hfactor : √Real.pi * (-(x : ℝ) / √2) / (-2 * (x : ℝ)) * (1 / √2 / (√Real.pi / 2)) =
        1 / 2 := by
      have hcancel : √Real.pi * (-(x : ℝ) / √2) / (-2 * (x : ℝ)) * (1 / √2 / (√Real.pi / 2)) =
          1 / (√2 * √2) := by
        field_simp
      rw [hcancel, hroot]
    have hsplit : √Real.pi * (-(x : ℝ) / √2) * Numerics.erfcx (-(x : ℝ) / √2) /
        (-2 * (x : ℝ)) * (1 / √2 / (√Real.pi / 2)) / Real.exp ((x : ℝ) ^ 2 / 2) =
        √Real.pi * (-(x : ℝ) / √2) / (-2 * (x : ℝ)) * (1 / √2 / (√Real.pi / 2)) *
          Numerics.erfcx (-(x : ℝ) / √2) / Real.exp ((x : ℝ) ^ 2 / 2) := by
      ring
    rw [Numerics.ndtr_eq_erfcx, Real.exp_neg, hhalf, Real.sqrt_div Real.pi_pos.le, hfour, hsplit,
      hfactor]
    ring
  rw [hvalue] at h
  constructor
  · simp only [ndtrLower, RationalInterval.clamp]
    push_cast
    exact max_le h.1 (Numerics.ndtr_pos (x : ℝ)).le
  · simp only [ndtrLower, RationalInterval.clamp]
    push_cast
    exact le_min h.2 (Numerics.ndtr_lt_one (x : ℝ)).le

/-- The enclosures of `ndtrLower` stay within `[0, 1]`. -/
theorem ndtrLower_bounds (x : ℚ) (n : ℕ) : 0 ≤ (ndtrLower x n).lo ∧ (ndtrLower x n).hi ≤ 1 :=
  ⟨le_max_right _ _, min_le_right _ _⟩

/-- The leading enclosures of `ndtr x`: from the asymptotic expansion where it reaches and
`ndtrTail x ≤ 64 (n + 1)`, so that its exponential `exp (x² / 2)` is not much longer than the
precision, and from the bound of the tail otherwise. -/
def ndtrLeading (x : ℚ) (n : ℕ) : RationalInterval :=
  if n < ndtrExpansion x ∧ ndtrTail x ≤ 64 * (n + 1) then
    if x < 0 then ndtrLower x n else (point 1).sub (ndtrLower (-x) n)
  else if x < 0 then ⟨0, 1 / 2 ^ (n + 1)⟩
  else ⟨1 - 1 / 2 ^ (n + 1), 1⟩

/-- Enclosures of `Numerics.ndtr x` at a rational `x`: `(erf (x / √2) + 1) / 2`, cut to
`[0, 1]`, after the leading enclosures `ndtrLeading` of the tails, where the series is not
summed. -/
def ndtr (x : ℚ) (n : ℕ) : RationalInterval :=
  prefixed (ndtrLeading x) (max (ndtrTail x) (ndtrExpansion x))
    (fun m => (((erfScaled x m).add (point 1)).scale (1 / 2)).clamp 0 1) n

/-- The leading enclosures contain `ndtr x`. -/
theorem contains_ndtrLeading {x : ℚ} {n : ℕ} (hn : n < max (ndtrTail x) (ndtrExpansion x)) :
    (ndtrLeading x n).Contains (Numerics.ndtr x) := by
  unfold ndtrLeading
  by_cases hexpansion : n < ndtrExpansion x ∧ ndtrTail x ≤ 64 * (n + 1)
  · have hne := ne_zero_of_lt_ndtrExpansion hexpansion.1
    by_cases hneg : x < 0
    · simp only [hexpansion, and_self, hneg, ↓reduceIte]
      exact contains_ndtrLower hneg n
    · simp only [hexpansion, and_self, hneg, ↓reduceIte]
      have hpos : -x < 0 := by
        have := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hne)
        linarith
      have h := contains_sub (contains_point 1) (contains_ndtrLower hpos n)
      have hvalue : ((1 : ℚ) : ℝ) - Numerics.ndtr ((-x : ℚ) : ℝ) = Numerics.ndtr (x : ℝ) := by
        push_cast
        rw [Numerics.ndtr_neg]
        ring
      rwa [hvalue] at h
  · have htail : n < ndtrTail x := by
      by_contra hge
      rcases lt_max_iff.mp hn with h | h
      · exact hge h
      · exact hexpansion ⟨h, by omega⟩
    obtain ⟨hlarge, hsquare⟩ := two_mul_le_sq_of_lt_ndtrTail htail
    by_cases hneg : x < 0
    · simp only [hexpansion, hneg, ↓reduceIte]
      have hx : (x : ℝ) ≤ -2 := by
        have hrational : x ≤ -2 := by
          rw [abs_of_neg hneg] at hlarge
          linarith
        exact_mod_cast hrational
      constructor
      · simpa using (Numerics.ndtr_pos (x : ℝ)).le
      · have hbound := Numerics.ndtr_le_one_div_two_pow hx hsquare
        push_cast
        exact hbound
    · simp only [hexpansion, hneg, ↓reduceIte]
      have hx : -(x : ℝ) ≤ -2 := by
        have hrational : 2 ≤ x := by
          rwa [abs_of_nonneg (not_lt.mp hneg)] at hlarge
        have hreal : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hrational
        linarith
      have hbound := Numerics.ndtr_le_one_div_two_pow hx (by rwa [neg_sq])
      rw [Numerics.ndtr_neg] at hbound
      constructor
      · push_cast
        linarith
      · simpa using (Numerics.ndtr_lt_one (x : ℝ)).le

/--
**The enclosures of the normal distribution function converge.** At every rational `x`, the
enclosures `Enclosure.ndtr x` contain `Numerics.ndtr x`, and their endpoints tend to it.
-/
theorem converges_ndtr (x : ℚ) : Converges (ndtr x) (Numerics.ndtr (x : ℝ)) := by
  have hvalue : ((1 / 2 : ℚ) : ℝ) * (Numerics.erf ((x : ℝ) / √2) + ((1 : ℚ) : ℝ)) =
      Numerics.ndtr (x : ℝ) := by
    rw [Numerics.ndtr_eq_erf]
    push_cast
    ring
  have h := ((converges_erfScaled x).add (Converges.const 1)).scale (1 / 2)
  rw [hvalue] at h
  exact (h.clamp (by simpa using (Numerics.ndtr_pos (x : ℝ)).le)
    (by simpa using (Numerics.ndtr_lt_one (x : ℝ)).le)).prefixed fun _ hn =>
      contains_ndtrLeading hn

/-- The enclosures of the normal distribution function stay within `[0, 1]`. -/
theorem ndtr_bounds (x : ℚ) (n : ℕ) : 0 ≤ (ndtr x n).lo ∧ (ndtr x n).hi ≤ 1 := by
  have hpower : (1 : ℚ) / 2 ^ (n + 1) ≤ 1 :=
    div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hlower := ndtrLower_bounds
  unfold ndtr prefixed ndtrLeading
  split_ifs
  · exact hlower x n
  · simp only [RationalInterval.sub, RationalInterval.add_def, RationalInterval.neg, point]
    exact ⟨by linarith [(hlower (-x) n).2], by linarith [(hlower (-x) n).1]⟩
  · exact ⟨le_rfl, hpower⟩
  · exact ⟨sub_nonneg.mpr hpower, le_rfl⟩
  · exact ⟨le_max_right _ _, min_le_right _ _⟩

end FloatLib.Numerics.Enclosure
