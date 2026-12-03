/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.SpecialFunctions.EulerMaclaurin
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Hurwitz zeta series by the Euler–Maclaurin formula

For `1 < s` and `0 < c`, the series `∑ (i + c) ^ (-s)` over the naturals, which is the Hurwitz
zeta function `ζ (s, c)`, is close to a closed expression in `c` when `c` is large
([DLMF 25.11.43](https://dlmf.nist.gov/25.11.E43)):

`c ^ (1 - s) / (s - 1) + c ^ (-s) / 2 +
  ∑ j < 2 k - 1, B_{j+2} / (j + 2)! (s)_{j+1} c ^ (-s - j - 1)`,

with the Bernoulli numbers `B` and the rising products `(s)_j = s (s + 1) ⋯ (s + j - 1)`.
`abs_hasSum_rpow_sub_le` bounds the difference by
`4 / (2 π) ^ (2 k) (s)_{2 k - 1} c ^ (-s - 2 k + 1)`, for every sum `T` of the series, `1 < s`,
`0 < c` and `k ≥ 1`. The enclosures choose the shift `c` and the order `k` so that this bound
tends to zero.

The same formula at `s = 1`, where the series diverges, is about the limit of
`log (L + c) - ∑ i < L, 1 / (i + c)`, which is the digamma function at `c`:
`abs_tendsto_log_sub_harmonic_sub_le` puts it within `4 (2 k - 1)! / (2 π) ^ (2 k) / c ^ (2 k)` of
`log c - 1 / (2 c) - ∑ j < 2 k - 1, B_{j+2} / (j + 2) / c ^ (j + 2)`
([DLMF 5.11.2](https://dlmf.nist.gov/5.11.E2)).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Nat Topology

namespace FloatLib.Numerics

/-- The function `(t + c) ^ (-s)` with its derivatives: the derivative of order `j` is
`(-1) ^ j (s)_j (t + c) ^ (-s - j)`. -/
private noncomputable def kernel (s c : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  (-1) ^ j * (∏ i ∈ Finset.range j, (s + (i : ℝ))) * (t + c) ^ (-s - (j : ℝ))

/-- Each member of the chain has the next one as its derivative, where `t + c` is positive. -/
private theorem hasDerivAt_kernel (s : ℝ) {c t : ℝ} (ht : 0 < t + c) (j : ℕ) :
    HasDerivAt (kernel s c j) (kernel s c (j + 1) t) t := by
  have hbase : HasDerivAt (fun t : ℝ => t + c) 1 t := (hasDerivAt_id t).add_const c
  have hpower := ((Real.hasDerivAt_rpow_const (p := -s - (j : ℝ)) (Or.inl ht.ne')).comp t
    hbase).const_mul ((-1 : ℝ) ^ j * ∏ i ∈ Finset.range j, (s + (i : ℝ)))
  have hexponent : -s - ((j + 1 : ℕ) : ℝ) = -s - (j : ℝ) - 1 := by
    push_cast
    ring
  have hvalue : (-1 : ℝ) ^ j * (∏ i ∈ Finset.range j, (s + (i : ℝ))) *
      ((-s - (j : ℝ)) * (t + c) ^ (-s - (j : ℝ) - 1) * 1) = kernel s c (j + 1) t := by
    rw [kernel, hexponent, Finset.prod_range_succ, pow_succ]
    ring
  rw [hvalue] at hpower
  exact hpower

/-- The products `(s)_j` are positive for a positive `s`. -/
private theorem prod_pos {s : ℝ} (hs : 0 < s) (j : ℕ) :
    0 < ∏ i ∈ Finset.range j, (s + (i : ℝ)) :=
  Finset.prod_pos fun i _ => by linarith [Nat.cast_nonneg (α := ℝ) i]

/-- A member of the chain tends to zero at infinity. -/
private theorem tendsto_kernel {s : ℝ} (hs : 0 < s) (c : ℝ) (j : ℕ) :
    Tendsto (fun L : ℕ => kernel s c j ((L : ℝ) + 0)) atTop (𝓝 0) := by
  have hexponent : 0 < s + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hshift : Tendsto (fun L : ℕ => (L : ℝ) + 0 + c) atTop atTop := by
    simp only [add_zero]
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hpower := (tendsto_rpow_neg_atTop hexponent).comp hshift
  have h := hpower.const_mul ((-1 : ℝ) ^ j * ∏ i ∈ Finset.range j, (s + (i : ℝ)))
  rw [mul_zero] at h
  refine h.congr fun L => ?_
  simp only [kernel, Function.comp_apply]
  congr 2
  ring

/-- The main terms of the Euler–Maclaurin formula for `∑ i < L, (i + c) ^ (-s)` without the
integral: half the difference of the end values and the Bernoulli corrections up to the order
`2 k`. -/
private noncomputable def corrections (s c : ℝ) (k L : ℕ) : ℝ :=
  (kernel s c 0 ((0 : ℕ) : ℝ) - kernel s c 0 ((0 + L : ℕ) : ℝ)) / 2 +
    ∑ j ∈ Finset.range (2 * k - 1), (-1) ^ j * (bernoulli (j + 2) : ℝ) / ((j + 2)! : ℝ) *
      (kernel s c (j + 1) ((0 + L : ℕ) : ℝ) - kernel s c (j + 1) ((0 : ℕ) : ℝ))

/-- The bound on the remainder of the order `2 k`: `4 / (2 π) ^ (2 k) (s)_{2 k - 1}
c ^ (-s - (2 k - 1))`. -/
private noncomputable def remainderBound (s c : ℝ) (k : ℕ) : ℝ :=
  4 / (2 * Real.pi) ^ (2 * k) * (∏ i ∈ Finset.range (2 * k - 1), (s + (i : ℝ))) *
    c ^ (-s - ((2 * k - 1 : ℕ) : ℝ))

/-- For `0 < s`, `0 < c` and `k ≥ 1`, the sum of `(i + c) ^ (-s)` over `i < L` is within the
remainder bound of its integral plus the corrections. -/
private theorem abs_sum_sub_integral_le {s c : ℝ} (hs0 : 0 < s) (hc : 0 < c) {k : ℕ}
    (hk : k ≠ 0) (L : ℕ) :
    |∑ i ∈ Finset.range L, kernel s c 0 ((0 + i : ℕ) : ℝ) -
      ((∫ t in ((0 : ℕ) : ℝ)..((0 + L : ℕ) : ℝ), kernel s c 0 t) + corrections s c k L)| ≤
        remainderBound s c k := by
  have hpositive : ∀ t : ℝ, 0 ≤ t → 0 < t + c := fun t ht => by linarith
  have hchain : ∀ j, ∀ t ∈ Icc ((0 : ℕ) : ℝ) ((0 + L : ℕ) : ℝ),
      HasDerivAt (kernel s c j) (kernel s c (j + 1) t) t := fun j t ht =>
    hasDerivAt_kernel s (hpositive t (by simpa using ht.1)) j
  have horder : 2 * k - 1 + 1 = 2 * k := by omega
  have hle : ((0 : ℕ) : ℝ) ≤ ((0 + L : ℕ) : ℝ) := by exact_mod_cast Nat.zero_le _
  -- The integral of the last derivative, which is positive.
  have hlast : ∫ t in ((0 : ℕ) : ℝ)..((0 + L : ℕ) : ℝ), |kernel s c (2 * k) t| ≤
      (∏ i ∈ Finset.range (2 * k - 1), (s + (i : ℝ))) * c ^ (-s - ((2 * k - 1 : ℕ) : ℝ)) := by
    have hnonneg : ∀ t ∈ uIcc ((0 : ℕ) : ℝ) ((0 + L : ℕ) : ℝ), 0 ≤ kernel s c (2 * k) t := by
      intro t ht
      rw [uIcc_of_le hle] at ht
      rw [kernel, pow_mul]
      have ht0 : 0 < t + c := hpositive t (by simpa using ht.1)
      have : 0 < ∏ i ∈ Finset.range (2 * k), (s + (i : ℝ)) := prod_pos hs0 (2 * k)
      have : 0 < (t + c) ^ (-s - ((2 * k : ℕ) : ℝ)) := Real.rpow_pos_of_pos ht0 _
      norm_num
      positivity
    have hderiv : ∀ t ∈ uIcc ((0 : ℕ) : ℝ) ((0 + L : ℕ) : ℝ),
        HasDerivAt (kernel s c (2 * k - 1)) (kernel s c (2 * k) t) t := by
      intro t ht
      rw [uIcc_of_le hle] at ht
      have h := hasDerivAt_kernel s (hpositive t (by simpa using ht.1)) (2 * k - 1)
      rwa [horder] at h
    have hcontinuous : ContinuousOn (kernel s c (2 * k))
        (uIcc ((0 : ℕ) : ℝ) ((0 + L : ℕ) : ℝ)) := fun t ht => by
      rw [uIcc_of_le hle] at ht
      exact (hasDerivAt_kernel s (hpositive t (by simpa using ht.1)) (2 * k)).continuousAt
        |>.continuousWithinAt
    have hcongr : ∫ t in ((0 : ℕ) : ℝ)..((0 + L : ℕ) : ℝ), |kernel s c (2 * k) t| =
        ∫ t in ((0 : ℕ) : ℝ)..((0 + L : ℕ) : ℝ), kernel s c (2 * k) t :=
      intervalIntegral.integral_congr fun t ht => abs_of_nonneg (hnonneg t ht)
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      hcontinuous.intervalIntegrable]
    have hodd : (-1 : ℝ) ^ (2 * k - 1) = -1 := Odd.neg_one_pow ⟨k - 1, by omega⟩
    have hstart : kernel s c (2 * k - 1) ((0 : ℕ) : ℝ) =
        -((∏ i ∈ Finset.range (2 * k - 1), (s + (i : ℝ))) * c ^ (-s - ((2 * k - 1 : ℕ) : ℝ))) := by
      rw [kernel, hodd]
      push_cast
      ring_nf
    have hend : kernel s c (2 * k - 1) ((0 + L : ℕ) : ℝ) ≤ 0 := by
      have hpower := Real.rpow_pos_of_pos (hpositive ((0 + L : ℕ) : ℝ) (Nat.cast_nonneg _))
        (-s - ((2 * k - 1 : ℕ) : ℝ))
      have hproduct := prod_pos hs0 (2 * k - 1)
      rw [kernel, hodd]
      nlinarith [mul_pos hproduct hpower]
    rw [hstart]
    linarith
  have hsum := sum_eq_integral_add (F := kernel s c) 0 L (2 * k - 1) hchain
  have hremainder := abs_remainder_le (F := kernel s c) 0 L hk hchain
  rw [horder] at hsum
  have hfactorial : (0 : ℝ) < ((2 * k)! : ℝ) := by positivity
  have hdifference : ∑ i ∈ Finset.range L, kernel s c 0 ((0 + i : ℕ) : ℝ) -
      ((∫ t in ((0 : ℕ) : ℝ)..((0 + L : ℕ) : ℝ), kernel s c 0 t) + corrections s c k L) =
        (-1) ^ (2 * k - 1) / ((2 * k)! : ℝ) * remainder (kernel s c) 0 L (2 * k) := by
    rw [hsum, corrections]
    ring
  rw [hdifference, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos hfactorial, remainderBound]
  have : (0 : ℝ) < (2 * Real.pi) ^ (2 * k) := by positivity
  calc 1 / ((2 * k)! : ℝ) * |remainder (kernel s c) 0 L (2 * k)|
      ≤ 1 / ((2 * k)! : ℝ) * (4 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k) *
          ∫ t in ((0 : ℕ) : ℝ)..((0 + L : ℕ) : ℝ), |kernel s c (2 * k) t|) :=
        mul_le_mul_of_nonneg_left hremainder (by positivity)
    _ = 4 / (2 * Real.pi) ^ (2 * k) *
          ∫ t in ((0 : ℕ) : ℝ)..((0 + L : ℕ) : ℝ), |kernel s c (2 * k) t| := by
        field_simp
    _ ≤ 4 / (2 * Real.pi) ^ (2 * k) * ((∏ i ∈ Finset.range (2 * k - 1), (s + (i : ℝ))) *
          c ^ (-s - ((2 * k - 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hlast (by positivity)
    _ = _ := by ring

/-- The corrections tend to their value without the far end, as the number of terms grows. -/
private theorem tendsto_corrections {s : ℝ} (hs0 : 0 < s) (c : ℝ) (k : ℕ) :
    Tendsto (corrections s c k) atTop
      (𝓝 (c ^ (-s) / 2 + ∑ j ∈ Finset.range (2 * k - 1),
        (bernoulli (j + 2) : ℝ) / ((j + 2)! : ℝ) * (∏ i ∈ Finset.range (j + 1), (s + (i : ℝ))) *
          c ^ (-s - ((j + 1 : ℕ) : ℝ)))) := by
  have hcast : ∀ L : ℕ, ((0 + L : ℕ) : ℝ) = (L : ℝ) + 0 := fun L => by push_cast; ring
  have hzero : ∀ j : ℕ, Tendsto (fun L : ℕ => kernel s c j ((0 + L : ℕ) : ℝ)) atTop (𝓝 0) := by
    intro j
    simp only [hcast]
    exact tendsto_kernel hs0 c j
  have hlimit : Tendsto (corrections s c k) atTop
      (𝓝 ((kernel s c 0 ((0 : ℕ) : ℝ) - 0) / 2 +
        ∑ j ∈ Finset.range (2 * k - 1), (-1) ^ j * (bernoulli (j + 2) : ℝ) / ((j + 2)! : ℝ) *
          (0 - kernel s c (j + 1) ((0 : ℕ) : ℝ)))) := by
    refine Tendsto.add ?_ ?_
    · exact (tendsto_const_nhds.sub (hzero 0)).div_const _
    · exact tendsto_finsetSum _ fun j _ => ((hzero (j + 1)).sub tendsto_const_nhds).const_mul _
  have hvalue : (kernel s c 0 ((0 : ℕ) : ℝ) - 0) / 2 +
      ∑ j ∈ Finset.range (2 * k - 1), (-1) ^ j * (bernoulli (j + 2) : ℝ) / ((j + 2)! : ℝ) *
        (0 - kernel s c (j + 1) ((0 : ℕ) : ℝ)) =
      c ^ (-s) / 2 + ∑ j ∈ Finset.range (2 * k - 1), (bernoulli (j + 2) : ℝ) / ((j + 2)! : ℝ) *
        (∏ i ∈ Finset.range (j + 1), (s + (i : ℝ))) * c ^ (-s - ((j + 1 : ℕ) : ℝ)) := by
    have hfirst : kernel s c 0 ((0 : ℕ) : ℝ) = c ^ (-s) := by simp [kernel]
    rw [hfirst, sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsign : (-1 : ℝ) ^ j * (-1) ^ (j + 1) = -1 := by
      rw [← pow_add, show j + (j + 1) = 2 * j + 1 by ring, pow_succ, pow_mul]
      norm_num
    rw [kernel]
    simp only [Nat.cast_zero, zero_add]
    calc (-1 : ℝ) ^ j * (bernoulli (j + 2) : ℝ) / ((j + 2)! : ℝ) *
          (0 - (-1) ^ (j + 1) * (∏ i ∈ Finset.range (j + 1), (s + (i : ℝ))) *
            c ^ (-s - ((j + 1 : ℕ) : ℝ)))
        = -((-1 : ℝ) ^ j * (-1) ^ (j + 1)) * ((bernoulli (j + 2) : ℝ) / ((j + 2)! : ℝ) *
            (∏ i ∈ Finset.range (j + 1), (s + (i : ℝ))) * c ^ (-s - ((j + 1 : ℕ) : ℝ))) := by
          ring
      _ = _ := by rw [hsign]; ring
  rwa [hvalue] at hlimit

/--
**The Hurwitz zeta series for a large shift.** For `1 < s`, `0 < c` and `k ≥ 1`, every sum `T`
of the series `∑ (i + c) ^ (-s)` is within `4 / (2 π) ^ (2 k) (s)_{2 k - 1} c ^ (-s - (2 k - 1))`
of `c ^ (1 - s) / (s - 1) + c ^ (-s) / 2` plus the Bernoulli corrections of the orders up to
`2 k`.
-/
theorem abs_hasSum_rpow_sub_le {s c : ℝ} (hs : 1 < s) (hc : 0 < c) {k : ℕ} (hk : k ≠ 0) {T : ℝ}
    (hT : HasSum (fun i : ℕ => ((i : ℝ) + c) ^ (-s)) T) :
    |T - (c ^ (1 - s) / (s - 1) + c ^ (-s) / 2 +
        ∑ j ∈ Finset.range (2 * k - 1), (bernoulli (j + 2) : ℝ) / ((j + 2)! : ℝ) *
          (∏ i ∈ Finset.range (j + 1), (s + (i : ℝ))) * c ^ (-s - ((j + 1 : ℕ) : ℝ)))| ≤
      4 / (2 * Real.pi) ^ (2 * k) * (∏ i ∈ Finset.range (2 * k - 1), (s + (i : ℝ))) *
        c ^ (-s - ((2 * k - 1 : ℕ) : ℝ)) := by
  have hs0 : 0 < s := by linarith
  have hpositive : ∀ t : ℝ, 0 ≤ t → 0 < t + c := fun t ht => by linarith
  have hintegral : ∀ L : ℕ, ∫ t in ((0 : ℕ) : ℝ)..((0 + L : ℕ) : ℝ), kernel s c 0 t =
      (c ^ (1 - s) - ((L : ℝ) + c) ^ (1 - s)) / (s - 1) := by
    intro L
    have hle : ((0 : ℕ) : ℝ) ≤ ((0 + L : ℕ) : ℝ) := by exact_mod_cast Nat.zero_le _
    have hderiv : ∀ t ∈ uIcc ((0 : ℕ) : ℝ) ((0 + L : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => (t + c) ^ (1 - s) / (1 - s)) (kernel s c 0 t) t := by
      intro t ht
      rw [uIcc_of_le hle] at ht
      have ht0 : 0 < t + c := hpositive t (by simpa using ht.1)
      have hbase : HasDerivAt (fun t : ℝ => t + c) 1 t := (hasDerivAt_id t).add_const c
      have h := ((Real.hasDerivAt_rpow_const (p := 1 - s) (Or.inl ht0.ne')).comp t
        hbase).div_const (1 - s)
      have hne : (1 : ℝ) - s ≠ 0 := by linarith
      have hvalue : (1 - s) * (t + c) ^ (1 - s - 1) * 1 / (1 - s) = kernel s c 0 t := by
        rw [kernel, show (1 : ℝ) - s - 1 = -s - ((0 : ℕ) : ℝ) by push_cast; ring]
        simp only [pow_zero, Finset.range_zero, Finset.prod_empty, one_mul, mul_one]
        field_simp
      rw [hvalue] at h
      exact h
    have hcontinuous : ContinuousOn (kernel s c 0) (uIcc ((0 : ℕ) : ℝ) ((0 + L : ℕ) : ℝ)) :=
      fun t ht => by
        rw [uIcc_of_le hle] at ht
        exact (hasDerivAt_kernel s (hpositive t (by simpa using ht.1)) 0).continuousAt
          |>.continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcontinuous.intervalIntegrable]
    have hne : (1 : ℝ) - s ≠ 0 := by linarith
    have hne' : s - 1 ≠ 0 := by linarith
    push_cast
    simp only [zero_add]
    field_simp
    ring
  have hterm : ∀ i : ℕ, kernel s c 0 ((0 + i : ℕ) : ℝ) = ((i : ℝ) + c) ^ (-s) := by
    intro i
    simp [kernel]
  have hleft : Tendsto (fun L : ℕ => ∑ i ∈ Finset.range L, kernel s c 0 ((0 + i : ℕ) : ℝ))
      atTop (𝓝 T) := by
    simp only [hterm]
    exact hT.tendsto_sum_nat
  have hpowerLimit : Tendsto (fun L : ℕ => ((L : ℝ) + c) ^ (1 - s)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun L : ℕ => (L : ℝ) + c) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h := (tendsto_rpow_neg_atTop (show 0 < s - 1 by linarith)).comp hshift
    refine h.congr fun L => ?_
    simp only [Function.comp_apply]
    congr 1
    ring
  have hintegralLimit : Tendsto
      (fun L : ℕ => ∫ t in ((0 : ℕ) : ℝ)..((0 + L : ℕ) : ℝ), kernel s c 0 t) atTop
      (𝓝 (c ^ (1 - s) / (s - 1))) := by
    simp only [hintegral]
    have h := (tendsto_const_nhds (x := c ^ (1 - s))).sub hpowerLimit
    rw [sub_zero] at h
    exact h.div_const _
  have hlimit := le_of_tendsto'
    ((hleft.sub (hintegralLimit.add (tendsto_corrections hs0 c k))).abs)
    (abs_sum_sub_integral_le hs0 hc hk)
  rw [remainderBound, ← add_assoc] at hlimit
  exact hlimit

/--
**The harmonic sums for a large shift.** For `0 < c` and `k ≥ 1`, every limit `D` of
`log (L + c) - ∑ i < L, 1 / (i + c)` as `L` grows, which is the digamma function at `c`, is
within `4 (2 k - 1)! / (2 π) ^ (2 k) / c ^ (2 k)` of `log c - 1 / (2 c)` minus the Bernoulli
corrections `B_{j+2} / (j + 2) / c ^ (j + 2)` of the orders up to `2 k` (DLMF 5.11.2).
-/
theorem abs_tendsto_log_sub_harmonic_sub_le {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : k ≠ 0) {D : ℝ}
    (hD : Tendsto (fun L : ℕ => Real.log ((L : ℝ) + c) -
      ∑ i ∈ Finset.range L, 1 / ((i : ℝ) + c)) atTop (𝓝 D)) :
    |D - (Real.log c - 1 / (2 * c) -
        ∑ j ∈ Finset.range (2 * k - 1), (bernoulli (j + 2) : ℝ) / ((j : ℝ) + 2) /
          c ^ (j + 2))| ≤
      4 * ((2 * k - 1)! : ℝ) / (2 * Real.pi) ^ (2 * k) / c ^ (2 * k) := by
  have hpositive : ∀ t : ℝ, 0 ≤ t → 0 < t + c := fun t ht => by linarith
  have hkernel : ∀ t : ℝ, 0 < t + c → kernel 1 c 0 t = 1 / (t + c) := by
    intro t _
    rw [kernel]
    simp only [pow_zero, Finset.range_zero, Finset.prod_empty, one_mul, Nat.cast_zero, sub_zero]
    rw [Real.rpow_neg_one, one_div]
  have hintegral : ∀ L : ℕ, ∫ t in ((0 : ℕ) : ℝ)..((0 + L : ℕ) : ℝ), kernel 1 c 0 t =
      Real.log ((L : ℝ) + c) - Real.log c := by
    intro L
    have hle : ((0 : ℕ) : ℝ) ≤ ((0 + L : ℕ) : ℝ) := by exact_mod_cast Nat.zero_le _
    have hderiv : ∀ t ∈ uIcc ((0 : ℕ) : ℝ) ((0 + L : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => Real.log (t + c)) (kernel 1 c 0 t) t := by
      intro t ht
      rw [uIcc_of_le hle] at ht
      have ht0 : 0 < t + c := hpositive t (by simpa using ht.1)
      have hbase : HasDerivAt (fun t : ℝ => t + c) 1 t := (hasDerivAt_id t).add_const c
      have h := (Real.hasDerivAt_log ht0.ne').comp t hbase
      have hvalue : (t + c)⁻¹ * 1 = 1 / (t + c) := by rw [mul_one, one_div]
      rw [hvalue] at h
      rw [hkernel t ht0]
      exact h
    have hcontinuous : ContinuousOn (kernel 1 c 0) (uIcc ((0 : ℕ) : ℝ) ((0 + L : ℕ) : ℝ)) :=
      fun t ht => by
        rw [uIcc_of_le hle] at ht
        exact (hasDerivAt_kernel 1 (hpositive t (by simpa using ht.1)) 0).continuousAt
          |>.continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcontinuous.intervalIntegrable]
    push_cast
    simp only [zero_add]
  have hterm : ∀ i : ℕ, kernel 1 c 0 ((0 + i : ℕ) : ℝ) = 1 / ((i : ℝ) + c) := by
    intro i
    rw [hkernel _ (hpositive _ (Nat.cast_nonneg _))]
    push_cast
    simp only [zero_add]
  have hfinite := abs_sum_sub_integral_le (s := 1) one_pos hc hk
  simp only [hterm, hintegral] at hfinite
  have hshape : ∀ L : ℕ, ∑ i ∈ Finset.range L, 1 / ((i : ℝ) + c) -
      (Real.log ((L : ℝ) + c) - Real.log c + corrections 1 c k L) =
      -((Real.log ((L : ℝ) + c) - ∑ i ∈ Finset.range L, 1 / ((i : ℝ) + c)) -
        (Real.log c - corrections 1 c k L)) := fun L => by ring
  simp only [hshape, abs_neg] at hfinite
  have hlimit := le_of_tendsto'
    ((hD.sub (tendsto_const_nhds.sub (tendsto_corrections one_pos c k))).abs) hfinite
  have hproduct : ∀ j : ℕ, ∏ i ∈ Finset.range j, ((1 : ℝ) + (i : ℝ)) = (j ! : ℝ) := by
    intro j
    have h := Finset.prod_range_add_one_eq_factorial j
    have hcast := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at hcast
    rw [← hcast]
    exact Finset.prod_congr rfl fun i _ => add_comm _ _
  have hmain : Real.log c - (c ^ (-(1 : ℝ)) / 2 +
      ∑ j ∈ Finset.range (2 * k - 1), (bernoulli (j + 2) : ℝ) / ((j + 2)! : ℝ) *
        (∏ i ∈ Finset.range (j + 1), ((1 : ℝ) + (i : ℝ))) * c ^ (-(1 : ℝ) - ((j + 1 : ℕ) : ℝ))) =
      Real.log c - 1 / (2 * c) -
        ∑ j ∈ Finset.range (2 * k - 1), (bernoulli (j + 2) : ℝ) / ((j : ℝ) + 2) / c ^ (j + 2) := by
    rw [Real.rpow_neg_one, sub_sub]
    congr 2
    · field_simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hexponent : -(1 : ℝ) - ((j + 1 : ℕ) : ℝ) = -((j + 2 : ℕ) : ℝ) := by push_cast; ring
      have hfactorial : (((j + 2)! : ℕ) : ℝ) = ((j : ℝ) + 2) * ((j + 1)! : ℝ) := by
        rw [show j + 2 = (j + 1) + 1 by ring, Nat.factorial_succ]
        push_cast
        ring
      have : (0 : ℝ) < ((j + 1)! : ℝ) := by positivity
      have : (0 : ℝ) < (j : ℝ) + 2 := by positivity
      rw [hproduct, hexponent, Real.rpow_neg hc.le, Real.rpow_natCast, hfactorial]
      field_simp
  have hbound : remainderBound 1 c k =
      4 * ((2 * k - 1)! : ℝ) / (2 * Real.pi) ^ (2 * k) / c ^ (2 * k) := by
    have hexponent : -(1 : ℝ) - ((2 * k - 1 : ℕ) : ℝ) = -((2 * k : ℕ) : ℝ) := by
      have h : ((2 * k - 1 : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [h]
      ring
    rw [remainderBound, hproduct, hexponent, Real.rpow_neg hc.le, Real.rpow_natCast]
    field_simp
  rwa [hmain, hbound] at hlimit

end FloatLib.Numerics
