/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.SpecialFunctions.Digamma
public import FloatLib.Numerics.SpecialFunctions.Zeta

/-!
# The polygamma functions

`Numerics.polygamma n x` is the polygamma function `ψ⁽ⁿ⁾ x`: the digamma function for `n = 0`,
and for `n ≥ 1` the series `(-1) ^ (n + 1) n ! ∑ 1 / (x + i) ^ (n + 1)` over the naturals `i`
([DLMF 25.11.12](https://dlmf.nist.gov/25.11.E12), with the defining series for the Hurwitz
zeta function). We use the series as our definition at positive orders. Its identification with
the iterated derivative of digamma is outside the scope of the proofs here. The statements
exclude zero and the negative integers.

## Main statements

* `polygamma_zero`: `polygamma 0 = digamma`.
* `polygamma_eq_zeta`: for `n ≥ 1` and `0 < x`, `ψ⁽ⁿ⁾ x = (-1) ^ (n + 1) n ! ζ (n + 1, x)`.
* `polygamma_eq_sum_add`: for `n ≥ 1`, `x` not a pole and `0 < x + m`,
  `ψ⁽ⁿ⁾ x = (-1) ^ (n + 1) n ! (∑ i < m, 1 / (x + i) ^ (n + 1) + ζ (n + 1, x + m))`, which carries
  a negative argument to a positive one.
* `polygamma_ne_zero`, `polygamma_neg_iff`: for `n ≥ 1` and `0 < x` the value is not zero, and it
  is negative exactly for an even `n`.
* `abs_polygamma_sub_polygamma_le`: between two positive arguments `ψ⁽ⁿ⁾` changes by at most
  `(n + 1)! (1 / m ^ (n + 2) + 1 / ((n + 1) m ^ (n + 1)))` times their distance, for the smaller
  argument `m` and every `n`, which is how an error of the argument is propagated.
-/

@[expose] public section

open Real Filter
open scoped Topology Nat

noncomputable section

namespace FloatLib.Numerics

/-- The polygamma function `ψ⁽ⁿ⁾ x`: the digamma function for `n = 0`, and
`(-1) ^ (n + 1) n ! ∑ 1 / (x + i) ^ (n + 1)` for `n ≥ 1`. -/
def polygamma (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then digamma x
  else (-1) ^ (n + 1) * (n ! : ℝ) * ∑' i : ℕ, 1 / (x + (i : ℝ)) ^ (n + 1)

/-- `ψ⁽⁰⁾` is the digamma function. -/
@[simp] theorem polygamma_zero (x : ℝ) : polygamma 0 x = digamma x := by
  simp [polygamma]

/-- For a positive base, the term of the series is the power of the zeta function. -/
private theorem one_div_pow_eq_rpow (n : ℕ) {x : ℝ} (hx : 0 < x) (i : ℕ) :
    1 / (x + (i : ℝ)) ^ (n + 1) = ((i : ℝ) + x) ^ (-((n + 1 : ℕ) : ℝ)) := by
  have hbase : (0 : ℝ) < (i : ℝ) + x := by positivity
  rw [Real.rpow_neg hbase.le, Real.rpow_natCast, add_comm, one_div]

/-- For `n ≥ 1` and `0 < x`, `ψ⁽ⁿ⁾ x = (-1) ^ (n + 1) n ! ζ (n + 1, x)`. -/
theorem polygamma_eq_zeta {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : 0 < x) :
    polygamma n x = (-1) ^ (n + 1) * (n ! : ℝ) * zeta ((n + 1 : ℕ) : ℝ) x := by
  rw [polygamma, ite_eq_right hn, zeta]
  congr 1
  exact tsum_congr fun i => one_div_pow_eq_rpow n hx i

/-- The series of `ψ⁽ⁿ⁾` converges for `n ≥ 1` where `x + m` is positive for a natural `m`. -/
theorem summable_polygamma {n : ℕ} (hn : n ≠ 0) {x : ℝ} {m : ℕ} (hm : 0 < x + (m : ℝ)) :
    Summable fun i : ℕ => 1 / (x + (i : ℝ)) ^ (n + 1) := by
  have hs : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by
    have : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    exact_mod_cast Nat.lt_succ_of_le this
  have htail := summable_zeta hs hm
  rw [← summable_nat_add_iff m]
  refine htail.congr fun i => ?_
  rw [← one_div_pow_eq_rpow n hm i]
  push_cast
  ring_nf

/--
**The polygamma function at a shifted argument.** For `n ≥ 1` and `0 < x + m`,
`ψ⁽ⁿ⁾ x = (-1) ^ (n + 1) n ! (∑ i < m, 1 / (x + i) ^ (n + 1) + ζ (n + 1, x + m))`.
-/
theorem polygamma_eq_sum_add {n : ℕ} (hn : n ≠ 0) {x : ℝ} {m : ℕ} (hm : 0 < x + (m : ℝ)) :
    polygamma n x = (-1) ^ (n + 1) * (n ! : ℝ) *
      (∑ i ∈ Finset.range m, 1 / (x + (i : ℝ)) ^ (n + 1) +
        zeta ((n + 1 : ℕ) : ℝ) (x + (m : ℝ))) := by
  have hsplit := (summable_polygamma hn hm).sum_add_tsum_nat_add m
  rw [polygamma, ite_eq_right hn, ← hsplit, zeta]
  congr 2
  refine tsum_congr fun i => ?_
  rw [← one_div_pow_eq_rpow n hm i]
  push_cast
  ring_nf

/-- For `n ≥ 1` and `0 < x`, `ψ⁽ⁿ⁾ x` is not zero. -/
theorem polygamma_ne_zero {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : 0 < x) : polygamma n x ≠ 0 := by
  have hs : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by
    have : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    exact_mod_cast Nat.lt_succ_of_le this
  rw [polygamma_eq_zeta hn hx]
  have hfactorial : (0 : ℝ) < (n ! : ℝ) := by positivity
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hfactorial.ne')
    (zeta_pos hs hx).ne'

/-- For `n ≥ 1` and `0 < x`, `ψ⁽ⁿ⁾ x` is negative exactly for an even `n`. -/
theorem polygamma_neg_iff {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : 0 < x) :
    polygamma n x < 0 ↔ Even n := by
  have hs : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by
    have : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    exact_mod_cast Nat.lt_succ_of_le this
  have hpositive : 0 < (n ! : ℝ) * zeta ((n + 1 : ℕ) : ℝ) x :=
    mul_pos (by positivity) (zeta_pos hs hx)
  rw [polygamma_eq_zeta hn hx, mul_assoc]
  rcases Nat.even_or_odd n with heven | hodd
  · have hsign : (-1 : ℝ) ^ (n + 1) = -1 := (Even.add_one heven).neg_one_pow
    rw [hsign]
    exact ⟨fun _ => heven, fun _ => by linarith⟩
  · have hsign : (-1 : ℝ) ^ (n + 1) = 1 := (Odd.add_one hodd).neg_one_pow
    rw [hsign, one_mul]
    exact ⟨fun h => absurd h (not_lt.mpr hpositive.le),
      fun h => absurd h (Nat.not_even_iff_odd.mpr hodd)⟩

/-- For `0 < p ≤ q` and a natural `k`, `1 / p ^ k - 1 / q ^ k` is between `k (q - p) / q ^ (k + 1)`
and `k (q - p) / p ^ (k + 1)`. -/
private theorem one_div_pow_sub_bounds {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (k : ℕ) :
    k * (q - p) / q ^ (k + 1) ≤ 1 / p ^ k - 1 / q ^ k ∧
      1 / p ^ k - 1 / q ^ k ≤ k * (q - p) / p ^ (k + 1) := by
  have hq : 0 < q := hp.trans_le hpq
  have hpne : p ≠ 0 := hp.ne'
  have hqne : q ≠ 0 := hq.ne'
  have hgap : 0 ≤ q - p := sub_nonneg.mpr hpq
  have hlower := one_add_mul_le_pow (a := q / p - 1)
    (by have := div_pos hq hp; linarith) k
  have hupper := one_add_mul_le_pow (a := p / q - 1)
    (by have := div_pos hp hq; linarith) k
  rw [add_sub_cancel, div_pow] at hlower hupper
  constructor
  · have hstep : k * (q - p) / q ≤ q ^ k / p ^ k - 1 := by
      have h1 : (k : ℝ) * (q - p) / q ≤ k * (q / p - 1) := by
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
        rw [div_sub_one hpne]
        exact div_le_div_of_nonneg_left hgap hp hpq
      linarith
    calc k * (q - p) / q ^ (k + 1) = k * (q - p) / q / q ^ k := by rw [div_div, pow_succ']
      _ ≤ (q ^ k / p ^ k - 1) / q ^ k := div_le_div_of_nonneg_right hstep (pow_pos hq k).le
      _ = 1 / p ^ k - 1 / q ^ k := by field_simp
  · have hstep : 1 - p ^ k / q ^ k ≤ k * (q - p) / p := by
      have h1 : (k : ℝ) * (1 - p / q) ≤ k * (q - p) / p := by
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
        rw [one_sub_div hqne]
        exact div_le_div_of_nonneg_left hgap hp hpq
      linarith
    calc 1 / p ^ k - 1 / q ^ k = (1 - p ^ k / q ^ k) / p ^ k := by field_simp
      _ ≤ k * (q - p) / p / p ^ k := div_le_div_of_nonneg_right hstep (pow_pos hp k).le
      _ = k * (q - p) / p ^ (k + 1) := by rw [div_div, pow_succ']

/-- The sums of `1 / (i + u) ^ (k + 1)` are at most `1 / u ^ (k + 1) + 1 / (k u ^ k)`, for `0 < u`
and `k ≥ 1`. -/
private theorem sum_one_div_pow_le {u : ℝ} (hu : 0 < u) {k : ℕ} (hk : k ≠ 0) (L : ℕ) :
    ∑ i ∈ Finset.range L, 1 / ((i : ℝ) + u) ^ (k + 1) ≤ 1 / u ^ (k + 1) + 1 / (k * u ^ k) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hstrong : ∀ L : ℕ, ∑ i ∈ Finset.range (L + 1), 1 / ((i : ℝ) + u) ^ (k + 1) ≤
      1 / u ^ (k + 1) + (1 / u ^ k - 1 / ((L : ℝ) + u) ^ k) / k := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ]
      have hpos : (0 : ℝ) < (L : ℝ) + u := by positivity
      have hstep := (one_div_pow_sub_bounds hpos
        (show (L : ℝ) + u ≤ ((L + 1 : ℕ) : ℝ) + u by push_cast; linarith) k).1
      have hone : ((L + 1 : ℕ) : ℝ) + u - ((L : ℝ) + u) = 1 := by push_cast; ring
      rw [hone, mul_one] at hstep
      have hterm : 1 / (((L + 1 : ℕ) : ℝ) + u) ^ (k + 1) ≤
          (1 / ((L : ℝ) + u) ^ k - 1 / (((L + 1 : ℕ) : ℝ) + u) ^ k) / k := by
        rw [le_div_iff₀ hkpos, one_div_mul_eq_div]
        exact hstep
      have hsplit : (1 / u ^ k - 1 / (((L + 1 : ℕ) : ℝ) + u) ^ k) / k =
          (1 / u ^ k - 1 / ((L : ℝ) + u) ^ k) / k +
            (1 / ((L : ℝ) + u) ^ k - 1 / (((L + 1 : ℕ) : ℝ) + u) ^ k) / k := by ring
      rw [hsplit]
      linarith
  rcases L with _ | L
  · simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  · have h := hstrong L
    have hlast : (0 : ℝ) ≤ 1 / ((L : ℝ) + u) ^ k / k := by positivity
    have hform : 1 / ((k : ℝ) * u ^ k) = 1 / u ^ k / k := by rw [div_div, mul_comm]
    rw [hform]
    have hsplit : (1 / u ^ k - 1 / ((L : ℝ) + u) ^ k) / k =
        1 / u ^ k / k - 1 / ((L : ℝ) + u) ^ k / k := by ring
    rw [hsplit] at h
    linarith

/--
**The polygamma functions change slowly on the positive reals.** Between two positive arguments
`ψ⁽ⁿ⁾` changes by at most `(n + 1)! (1 / m ^ (n + 2) + 1 / ((n + 1) m ^ (n + 1)))` times their
distance, for the smaller argument `m`. For `n = 0` this is the bound of the digamma function.
-/
theorem abs_polygamma_sub_polygamma_le (n : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |polygamma n u - polygamma n v| ≤
      ((n + 1)! : ℝ) * (1 / min u v ^ (n + 2) + 1 / (((n : ℝ) + 1) * min u v ^ (n + 1))) *
        |u - v| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using abs_digamma_sub_digamma_le hu hv
  wlog huv : u ≤ v generalizing u v
  · have h := this hv hu (le_of_not_ge huv)
    rwa [abs_sub_comm, min_comm, abs_sub_comm v u] at h
  have hn0 : n ≠ 0 := hn.ne'
  have hsu := summable_polygamma hn0 (x := u) (m := 0) (by simpa using hu)
  have hsv := summable_polygamma hn0 (x := v) (m := 0) (by simpa using hv)
  have hbound : ∀ L : ℕ, |∑ i ∈ Finset.range L,
      (1 / (u + (i : ℝ)) ^ (n + 1) - 1 / (v + (i : ℝ)) ^ (n + 1))| ≤
      ((n : ℝ) + 1) * (v - u) * (1 / u ^ (n + 2) + 1 / (((n : ℝ) + 1) * u ^ (n + 1))) := by
    intro L
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range L,
        |1 / (u + (i : ℝ)) ^ (n + 1) - 1 / (v + (i : ℝ)) ^ (n + 1)| ≤
          ((n : ℝ) + 1) * (v - u) * (1 / ((i : ℝ) + u) ^ (n + 2)) := by
      intro i _
      have hp : (0 : ℝ) < u + i := by positivity
      have hq : (0 : ℝ) < v + i := by positivity
      have hb := one_div_pow_sub_bounds hp (show u + (i : ℝ) ≤ v + i by linarith) (n + 1)
      have hnonneg : 0 ≤ 1 / (u + (i : ℝ)) ^ (n + 1) - 1 / (v + (i : ℝ)) ^ (n + 1) :=
        le_trans (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
          (pow_pos hq _).le) hb.1
      rw [abs_of_nonneg hnonneg]
      refine hb.2.trans_eq ?_
      push_cast
      ring
    have hsum := sum_one_div_pow_le hu (k := n + 1) (Nat.succ_ne_zero n) L
    push_cast at hsum
    calc ∑ i ∈ Finset.range L, |1 / (u + (i : ℝ)) ^ (n + 1) - 1 / (v + (i : ℝ)) ^ (n + 1)|
        ≤ ∑ i ∈ Finset.range L, ((n : ℝ) + 1) * (v - u) * (1 / ((i : ℝ) + u) ^ (n + 2)) :=
          Finset.sum_le_sum hterm
      _ = ((n : ℝ) + 1) * (v - u) * ∑ i ∈ Finset.range L, 1 / ((i : ℝ) + u) ^ (n + 2) := by
          rw [Finset.mul_sum]
      _ ≤ ((n : ℝ) + 1) * (v - u) *
            (1 / u ^ (n + 2) + 1 / (((n : ℝ) + 1) * u ^ (n + 1))) :=
          mul_le_mul_of_nonneg_left hsum
            (mul_nonneg (by positivity) (sub_nonneg.mpr huv))
  have hlimit := le_of_tendsto' (hsu.hasSum.sub hsv.hasSum).tendsto_sum_nat.abs hbound
  rw [min_eq_left huv, polygamma, ite_eq_right hn0, polygamma, ite_eq_right hn0, ← mul_sub,
    abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
  calc (n ! : ℝ) * |∑' i : ℕ, 1 / (u + (i : ℝ)) ^ (n + 1) -
        ∑' i : ℕ, 1 / (v + (i : ℝ)) ^ (n + 1)|
      ≤ (n ! : ℝ) * (((n : ℝ) + 1) * (v - u) *
          (1 / u ^ (n + 2) + 1 / (((n : ℝ) + 1) * u ^ (n + 1)))) :=
        mul_le_mul_of_nonneg_left hlimit (Nat.cast_nonneg _)
    _ = ((n + 1)! : ℝ) * (1 / u ^ (n + 2) + 1 / (((n : ℝ) + 1) * u ^ (n + 1))) * (v - u) := by
        rw [Nat.factorial_succ]
        push_cast
        ring

end FloatLib.Numerics
