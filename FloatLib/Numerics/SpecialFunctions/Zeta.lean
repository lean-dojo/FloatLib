/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.SpecialFunctions.HurwitzZeta
public import FloatLib.Numerics.SpecialFunctions.PowerSlope
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The Hurwitz zeta function at real arguments

`Numerics.zeta s q` is the Hurwitz zeta function `ζ (s, q) = ∑ (i + q) ^ (-s)` over the naturals
`i`, the function `zeta` of the array libraries. The statements are for `1 < s` and `0 < q`,
where the series converges. At `q = 1` it is the real part of Mathlib's `riemannZeta`
(`zeta_one_eq_riemannZeta`).

## Main statements

* `summable_zeta`, `hasSum_zeta`, `zeta_pos`: the series converges, to a positive number.
* `zeta_eq_sum_add`: `ζ (s, q) = ∑ i < N, (i + q) ^ (-s) + ζ (s, q + N)`, which carries the second
  argument to a large one.
* `abs_zeta_sub_le`: for `s + 2 k ≤ c`, `ζ (s, c)` is within `4 / 6 ^ (2 k)` of
  `c ^ (-s) (c / (s - 1) + 1 / 2 + ∑ j < 2 k - 1, B_{j+2} / (j + 2)! (s)_{j+1} / c ^ (j + 1))`, by
  the Euler–Maclaurin formula. Every power of `c` in the expansion is `c ^ (-s)` times a
  rational power, so one irrational number is needed for it.
* `abs_zeta_sub_zeta_le`: `ζ` changes by at most `zetaExponentSlope s s' q |s - s'| +
  s' ζ (s' + 1, min q q') |q - q'|` between `(s, q)` and `(s', q')`, which is how the errors of
  its arguments are propagated. `abs_zeta_sub_zeta_left_le` and `abs_zeta_sub_zeta_right_le` are
  the two parts.
-/

@[expose] public section

open Real Filter
open scoped Topology Nat

noncomputable section

namespace FloatLib.Numerics

/-- The Hurwitz zeta function `ζ (s, q) = ∑ (i + q) ^ (-s)` over the naturals `i`. -/
def zeta (s q : ℝ) : ℝ :=
  ∑' i : ℕ, ((i : ℝ) + q) ^ (-s)

/-- The series of the Hurwitz zeta function converges for `1 < s` and `0 < q`. -/
theorem summable_zeta {s q : ℝ} (hs : 1 < s) (hq : 0 < q) :
    Summable fun i : ℕ => ((i : ℝ) + q) ^ (-s) := by
  have hbase : Summable fun i : ℕ => (i : ℝ) ^ (-s) := Real.summable_nat_rpow.mpr (by linarith)
  have hshift : Summable fun i : ℕ => ((i + 1 : ℕ) : ℝ) ^ (-s) :=
    (summable_nat_add_iff 1).mpr hbase
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (by positivity) _) (fun i => ?_)
    hshift
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

/-- The series sums to `ζ (s, q)` for `1 < s` and `0 < q`. -/
theorem hasSum_zeta {s q : ℝ} (hs : 1 < s) (hq : 0 < q) :
    HasSum (fun i : ℕ => ((i : ℝ) + q) ^ (-s)) (zeta s q) :=
  (summable_zeta hs hq).hasSum

/-- `0 < ζ (s, q)` for `1 < s` and `0 < q`. -/
theorem zeta_pos {s q : ℝ} (hs : 1 < s) (hq : 0 < q) : 0 < zeta s q := by
  have hfirst : 0 < (((0 : ℕ) : ℝ) + q) ^ (-s) :=
    Real.rpow_pos_of_pos (by rw [Nat.cast_zero, zero_add]; exact hq) _
  exact lt_of_lt_of_le hfirst (le_hasSum (hasSum_zeta hs hq) 0 fun i _ =>
    Real.rpow_nonneg (by positivity) _)

/-- `ζ (s, q) = ∑ i < N, (i + q) ^ (-s) + ζ (s, q + N)` for `1 < s` and `0 < q`. -/
theorem zeta_eq_sum_add {s q : ℝ} (hs : 1 < s) (hq : 0 < q) (N : ℕ) :
    zeta s q = ∑ i ∈ Finset.range N, ((i : ℝ) + q) ^ (-s) + zeta s (q + N) := by
  have h := (summable_zeta hs hq).sum_add_tsum_nat_add N
  rw [zeta, ← h, zeta]
  congr 1
  refine tsum_congr fun i => ?_
  congr 1
  push_cast
  ring

/-- At `q = 1` the function is the real part of Mathlib's Riemann zeta function, for `1 < s`. -/
theorem zeta_one_eq_riemannZeta {s : ℝ} (hs : 1 < s) : zeta s 1 = (riemannZeta (s : ℂ)).re := by
  have hterm : ∀ n : ℕ, 1 / ((n : ℂ) + 1) ^ (s : ℂ) = ((((n : ℝ) + 1) ^ (-s) : ℝ) : ℂ) := by
    intro n
    have hbase : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    rw [Complex.ofReal_cpow hbase, Complex.ofReal_neg, Complex.cpow_neg, one_div]
    push_cast
    rfl
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs)]
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re, zeta]

/--
**The Hurwitz zeta function at a large second argument.** For `1 < s`, `k ≥ 1` and
`s + 2 k ≤ c`, `ζ (s, c)` is within `4 / 6 ^ (2 k)` of
`c ^ (-s) (c / (s - 1) + 1 / 2 + ∑ j < 2 k - 1, B_{j+2} / (j + 2)! (s)_{j+1} / c ^ (j + 1))`.
-/
theorem abs_zeta_sub_le {s c : ℝ} (hs : 1 < s) {k : ℕ} (hk : k ≠ 0)
    (hc : s + 2 * (k : ℝ) ≤ c) :
    |zeta s c - c ^ (-s) * (c / (s - 1) + 1 / 2 +
        ∑ j ∈ Finset.range (2 * k - 1), (bernoulli (j + 2) : ℝ) / ((j + 2)! : ℝ) *
          (∏ i ∈ Finset.range (j + 1), (s + (i : ℝ))) / c ^ (j + 1))| ≤ 4 / 6 ^ (2 * k) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have h := abs_hasSum_rpow_sub_le hs hc0 hk (hasSum_zeta hs hc0)
  have hfirst : c ^ (1 - s) = c ^ (-s) * c := by
    rw [show (1 : ℝ) - s = -s + 1 by ring, Real.rpow_add hc0, Real.rpow_one]
  have hpower : ∀ j : ℕ, c ^ (-s - ((j : ℕ) : ℝ)) = c ^ (-s) / c ^ j := fun j => by
    rw [Real.rpow_sub hc0, Real.rpow_natCast]
  have hexpansion : c ^ (1 - s) / (s - 1) + c ^ (-s) / 2 +
      ∑ j ∈ Finset.range (2 * k - 1), (bernoulli (j + 2) : ℝ) / ((j + 2)! : ℝ) *
        (∏ i ∈ Finset.range (j + 1), (s + (i : ℝ))) * c ^ (-s - ((j + 1 : ℕ) : ℝ)) =
      c ^ (-s) * (c / (s - 1) + 1 / 2 +
        ∑ j ∈ Finset.range (2 * k - 1), (bernoulli (j + 2) : ℝ) / ((j + 2)! : ℝ) *
          (∏ i ∈ Finset.range (j + 1), (s + (i : ℝ))) / c ^ (j + 1)) := by
    rw [hfirst, mul_add, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpower (j + 1)]
      ring
  rw [hexpansion] at h
  refine h.trans ?_
  have hproduct : ∏ i ∈ Finset.range (2 * k - 1), (s + (i : ℝ)) ≤ c ^ (2 * k - 1) := by
    have hle := Finset.prod_le_prod₀ (s := Finset.range (2 * k - 1))
      (f := fun i : ℕ => s + (i : ℝ)) (g := fun _ => c)
      (fun i _ => by positivity) (fun i hi => by
        have hi' : (i : ℝ) ≤ 2 * (k : ℝ) := by
          have := Finset.mem_range.mp hi
          have hnat : i ≤ 2 * k := by omega
          exact_mod_cast hnat
        linarith)
    rwa [Finset.prod_const, Finset.card_range] at hle
  have hsmall : c ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by linarith)
  have hcpow : (0 : ℝ) < c ^ (2 * k - 1) := by positivity
  have hfactor : (∏ i ∈ Finset.range (2 * k - 1), (s + (i : ℝ))) *
      c ^ (-s - ((2 * k - 1 : ℕ) : ℝ)) ≤ 1 := by
    rw [hpower (2 * k - 1)]
    have hrpow : 0 ≤ c ^ (-s) := Real.rpow_nonneg hc0.le _
    calc (∏ i ∈ Finset.range (2 * k - 1), (s + (i : ℝ))) * (c ^ (-s) / c ^ (2 * k - 1))
        ≤ c ^ (2 * k - 1) * (1 / c ^ (2 * k - 1)) :=
          mul_le_mul hproduct (div_le_div_of_nonneg_right hsmall hcpow.le)
            (div_nonneg hrpow hcpow.le) hcpow.le
      _ = 1 := by field_simp
  have hpi : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hsix : (6 : ℝ) ^ (2 * k) ≤ (2 * Real.pi) ^ (2 * k) := pow_le_pow_left₀ (by norm_num) hpi _
  calc 4 / (2 * Real.pi) ^ (2 * k) * (∏ i ∈ Finset.range (2 * k - 1), (s + (i : ℝ))) *
        c ^ (-s - ((2 * k - 1 : ℕ) : ℝ))
      = 4 / (2 * Real.pi) ^ (2 * k) * ((∏ i ∈ Finset.range (2 * k - 1), (s + (i : ℝ))) *
          c ^ (-s - ((2 * k - 1 : ℕ) : ℝ))) := by ring
    _ ≤ 4 / (2 * Real.pi) ^ (2 * k) * 1 := mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ ≤ 4 / 6 ^ (2 * k) := by
        rw [mul_one]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hsix

/-- Two convergent series whose terms differ by at most `c` times those of a third have sums
that differ by at most `c` times its sum. -/
private theorem abs_sub_le_of_hasSum {f g h : ℕ → ℝ} {F G H c : ℝ} (hf : HasSum f F)
    (hg : HasSum g G) (hh : HasSum h H) (hbound : ∀ i, |f i - g i| ≤ c * h i) :
    |F - G| ≤ c * H := by
  have hmul := hh.mul_left c
  rw [abs_le]
  exact ⟨hasSum_le (fun i => (abs_le.mp (hbound i)).1) hmul.neg (hf.sub hg),
    hasSum_le (fun i => (abs_le.mp (hbound i)).2) (hf.sub hg) hmul⟩

/--
**The Hurwitz zeta function changes slowly in its second argument.** For `1 < s` and positive
`q` and `q'`, `|ζ (s, q) - ζ (s, q')| ≤ s ζ (s + 1, min q q') |q - q'|`.
-/
theorem abs_zeta_sub_zeta_right_le {s q q' : ℝ} (hs : 1 < s) (hq : 0 < q) (hq' : 0 < q') :
    |zeta s q - zeta s q'| ≤ s * zeta (s + 1) (min q q') * |q - q'| := by
  have hm : 0 < min q q' := lt_min hq hq'
  have h := abs_sub_le_of_hasSum (c := s * |q - q'|) (hasSum_zeta hs hq) (hasSum_zeta hs hq')
    (hasSum_zeta (by linarith : 1 < s + 1) hm) fun i => by
      have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      have ha : (0 : ℝ) < (i : ℝ) + q := by linarith
      have hb : (0 : ℝ) < (i : ℝ) + q' := by linarith
      have hc : (0 : ℝ) < (i : ℝ) + min q q' := by linarith
      have hmax : max (((i : ℝ) + q) ^ (-s - 1)) (((i : ℝ) + q') ^ (-s - 1)) ≤
          ((i : ℝ) + min q q') ^ (-(s + 1)) := by
        rw [show -s - 1 = -(s + 1) by ring]
        exact max_le
          (Real.rpow_le_rpow_of_nonpos hc (by linarith [min_le_left q q']) (by linarith))
          (Real.rpow_le_rpow_of_nonpos hc (by linarith [min_le_right q q']) (by linarith))
      calc |((i : ℝ) + q) ^ (-s) - ((i : ℝ) + q') ^ (-s)|
          ≤ |-s| * max (((i : ℝ) + q) ^ (-s - 1)) (((i : ℝ) + q') ^ (-s - 1)) *
              |(i : ℝ) + q - ((i : ℝ) + q')| := abs_rpow_sub_rpow_base_le ha hb (-s)
        _ ≤ s * ((i : ℝ) + min q q') ^ (-(s + 1)) * |q - q'| := by
            rw [abs_neg, abs_of_pos (by linarith : (0 : ℝ) < s), add_sub_add_left_eq_sub]
            gcongr
        _ = s * |q - q'| * ((i : ℝ) + min q q') ^ (-(s + 1)) := by ring
  calc |zeta s q - zeta s q'| ≤ s * |q - q'| * zeta (s + 1) (min q q') := h
    _ = s * zeta (s + 1) (min q q') * |q - q'| := by ring

/-- A bound of the change of the Hurwitz zeta function per unit of its first argument between
`s` and `s'`, at `q` (`abs_zeta_sub_zeta_left_le`):
`2 / (m - 1) (ζ ((m + 1) / 2, q) + ζ (M + (m - 1) / 2, q))` for the smaller `m` and the larger
`M` of the two. -/
def zetaExponentSlope (s s' q : ℝ) : ℝ :=
  2 / (min s s' - 1) *
    (zeta ((min s s' + 1) / 2) q + zeta (max s s' + (min s s' - 1) / 2) q)

/-- The bound is not negative for `1 < s`, `1 < s'` and `0 < q`. -/
theorem zetaExponentSlope_nonneg {s s' q : ℝ} (hs : 1 < s) (hs' : 1 < s') (hq : 0 < q) :
    0 ≤ zetaExponentSlope s s' q := by
  have hmin : 1 < min s s' := lt_min hs hs'
  have hmax : min s s' ≤ max s s' := min_le_max
  exact mul_nonneg (div_nonneg (by norm_num) (by linarith))
    (add_nonneg (zeta_pos (by linarith) hq).le (zeta_pos (by linarith) hq).le)

/--
**The Hurwitz zeta function changes slowly in its first argument.** For `1 < s`, `1 < s'` and
`0 < q`, `|ζ (s, q) - ζ (s', q)| ≤ zetaExponentSlope s s' q * |s - s'|`.
-/
theorem abs_zeta_sub_zeta_left_le {s s' q : ℝ} (hs : 1 < s) (hs' : 1 < s') (hq : 0 < q) :
    |zeta s q - zeta s' q| ≤ zetaExponentSlope s s' q * |s - s'| := by
  have hmin : 1 < min s s' := lt_min hs hs'
  have hmax : min s s' ≤ max s s' := min_le_max
  have hε : 0 < (min s s' - 1) / 2 := by linarith
  have hsum := (hasSum_zeta (by linarith : 1 < max s s' + (min s s' - 1) / 2) hq).add
    (hasSum_zeta (by linarith : 1 < (min s s' + 1) / 2) hq)
  have h := abs_sub_le_of_hasSum (c := |s - s'| / ((min s s' - 1) / 2)) (hasSum_zeta hs hq)
    (hasSum_zeta hs' hq) hsum fun i => by
      have ht : (0 : ℝ) < (i : ℝ) + q := by linarith [Nat.cast_nonneg (α := ℝ) i]
      have hpoint := abs_rpow_sub_rpow_exponent_le ht hε (u := -s) (v := -s')
        (lo := -max s s') (hi := -min s s')
        ⟨neg_le_neg (le_max_left _ _), neg_le_neg (min_le_left _ _)⟩
        ⟨neg_le_neg (le_max_right _ _), neg_le_neg (min_le_right _ _)⟩
      rw [show -s - -s' = -(s - s') by ring, abs_neg,
        show -max s s' - (min s s' - 1) / 2 = -(max s s' + (min s s' - 1) / 2) by ring,
        show -min s s' + (min s s' - 1) / 2 = -((min s s' + 1) / 2) by ring] at hpoint
      exact hpoint
  calc |zeta s q - zeta s' q|
      ≤ |s - s'| / ((min s s' - 1) / 2) *
          (zeta (max s s' + (min s s' - 1) / 2) q + zeta ((min s s' + 1) / 2) q) := h
    _ = zetaExponentSlope s s' q * |s - s'| := by
        rw [zetaExponentSlope]
        field_simp
        ring

/--
**The Hurwitz zeta function changes slowly in both arguments.** For `1 < s`, `1 < s'` and
positive `q` and `q'`,
`|ζ (s, q) - ζ (s', q')| ≤ zetaExponentSlope s s' q |s - s'| + s' ζ (s' + 1, min q q') |q - q'|`.
-/
theorem abs_zeta_sub_zeta_le {s s' q q' : ℝ} (hs : 1 < s) (hs' : 1 < s') (hq : 0 < q)
    (hq' : 0 < q') :
    |zeta s q - zeta s' q'| ≤
      zetaExponentSlope s s' q * |s - s'| + s' * zeta (s' + 1) (min q q') * |q - q'| :=
  (abs_sub_le (zeta s q) (zeta s' q) (zeta s' q')).trans
    (add_le_add (abs_zeta_sub_zeta_left_le hs hs' hq) (abs_zeta_sub_zeta_right_le hs' hq hq'))

end FloatLib.Numerics
