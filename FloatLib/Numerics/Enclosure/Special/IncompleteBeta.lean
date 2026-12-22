/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Elementary.Image
public import FloatLib.Numerics.Enclosure.Series
public import FloatLib.Numerics.Enclosure.Special.Gamma
public import FloatLib.Numerics.SpecialFunctions.IncompleteBeta

/-!
# Enclosures of the regularized incomplete beta function

`Enclosure.betainc a b x` are rational enclosures of `Numerics.betainc a b x = I_x (a, b)` at
rationals `a > 0`, `b > 0` and `0 < x < 1`, and they converge (`converges_betainc`).

`I_x (a, b) = exp (a log x + b log (1 - x) + lgamma (a + b) - lgamma (a + 1) - lgamma b)` times
the series `∑ ∏ j < k, x (a + b + j) / (a + 1 + j)`. The series has positive terms and rational
ratios that tend to `x`, so it is one of the series family (`betaincSeries`), and the
exponential of the exponent is the image of its enclosures under `exp`
(`RationalInterval.Converges.exp`). For `x ≤ 1 / 2` the enclosures are that product
(`betaincProduct`). For `x > 1 / 2` they are one minus the product for `I_{1 - x} (b, a)`, whose
series converges faster. Both are cut to `[0, 1]`.

At whole numbers `m ≥ 1` and `n ≥ 1` and a rational `0 ≤ x ≤ 1` the value itself is rational:
`betaincNat m n x` is `x ^ m ∑_{k < n} C(m - 1 + k, k) (1 - x) ^ k`, or one minus the sum for
`I_{1 - x} (n, m)` when `m < n`, so it adds `min m n` terms. In the first sum term `k + 1` is
term `k` times `(m + k) (1 - x) / (k + 1)`, and `Taylor.ratioSum` adds such sums by binary
splitting. `betaincNat_eq` proves it equal to `Numerics.betainc m n x`, by
`Numerics.betainc_natCast` and the reflection.
-/

@[expose] public section

namespace FloatLib.Numerics.Enclosure

open Filter RationalInterval
open scoped Topology

/-- For `0 < a`, `0 < b` and `0 ≤ x < 1`, the term ratios `x (a + b + k) / (a + 1 + k)` of the
series are at most `(1 + x) / 2` from the index `⌈2 x b / (1 - x)⌉` on. -/
theorem abs_betaincRatio_le {a b x : ℚ} (ha : 0 < a) (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x < 1)
    {k : ℕ} (hk : ⌈2 * x * b / (1 - x)⌉₊ ≤ k) :
    |x * (a + b + (k : ℚ)) / (a + 1 + (k : ℚ))| ≤ (1 + x) / 2 := by
  have hgap : 0 < 1 - x := by linarith
  have hdenominator : (0 : ℚ) < a + 1 + (k : ℚ) := by positivity
  have hcast : 2 * x * b / (1 - x) ≤ (k : ℚ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  rw [div_le_iff₀ hgap] at hcast
  rw [abs_of_nonneg (by positivity), div_le_iff₀ hdenominator]
  nlinarith [mul_nonneg hx0 hb.le, mul_nonneg hgap.le ha.le]

/-- The series `∑ ∏ j < k, x (a + b + j) / (a + 1 + j)` of the incomplete beta function at
`a > 0`, `b > 0` and `0 ≤ x < 1`, as a series with rational term ratios. -/
def betaincSeries (a b x : ℚ) (ha : 0 < a) (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    RatioSeries where
  ratio := fun k => x * (a + b + (k : ℚ)) / (a + 1 + (k : ℚ))
  start := ⌈2 * x * b / (1 - x)⌉₊
  decay := (1 + x) / 2
  decay_nonneg := by linarith
  decay_lt_one := by linarith
  ratio_le := fun _ hk => abs_betaincRatio_le ha hb hx0 hx1 hk

/-- The enclosures of `betaincSeries a b x` converge to the sum of the series, for `0 < x`. -/
theorem converges_betaincSeries {a b x : ℚ} (ha : 0 < a) (hb : 0 < b) (hx0 : 0 < x)
    (hx1 : x < 1) {sum : ℝ} (hsum : HasSum (Numerics.betaincTerm a b x) sum) :
    Converges (betaincSeries a b x ha hb hx0.le hx1).enclosure sum := by
  refine RatioSeries.converges_enclosure _ (hsum.congr_fun fun k => ?_)
  simp only [RatioSeries.term, betaincSeries, Numerics.betaincTerm]
  push_cast
  rfl

/-- Enclosures of the exponent
`a log x + b log (1 - x) + lgamma (a + b) - lgamma (a + 1) - lgamma b` of the factor of
`I_x (a, b)`. -/
def betaincExponent (a b x : ℚ) (n : ℕ) : RationalInterval :=
  (((((log x n).scale a).add ((log (1 - x) n).scale b)).add (lgamma (a + b) n)).sub
    (lgamma (a + 1) n)).sub (lgamma b n)

/-- The enclosures of the exponent converge, for `a > 0`, `b > 0` and `0 < x < 1`. -/
theorem converges_betaincExponent {a b x : ℚ} (ha : 0 < a) (hb : 0 < b) (hx0 : 0 < x)
    (hx1 : x < 1) :
    Converges (betaincExponent a b x)
      ((a : ℝ) * Real.log (x : ℝ) + (b : ℝ) * Real.log (1 - (x : ℝ)) +
        Numerics.lgamma ((a : ℝ) + (b : ℝ)) - Numerics.lgamma ((a : ℝ) + 1) -
          Numerics.lgamma (b : ℝ)) := by
  have hpole : ∀ q : ℚ, 0 < q → ∀ m : ℕ, q ≠ -(m : ℚ) := fun q hq m h => by
    linarith [Nat.cast_nonneg (α := ℚ) m]
  have h := (((((converges_log hx0).scale a).add
    ((converges_log (sub_pos.mpr hx1)).scale b)).add
    (converges_lgamma (hpole _ (add_pos ha hb)))).sub
    (converges_lgamma (hpole _ (by linarith : (0 : ℚ) < a + 1)))).sub
    (converges_lgamma (hpole _ hb))
  push_cast at h
  exact h

/-- Enclosures of `I_x (a, b)` from its series, at rationals `a > 0`, `b > 0` and `0 < x < 1`:
the image of the exponent under `exp`, times the series. They are defined at `x = 0` too, and
they enclose `I_x (a, b)` for `0 < x` (`converges_betaincProduct`). -/
def betaincProduct (a b x : ℚ) (ha : 0 < a) (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    RationalInterval :=
  (expImage (betaincExponent a b x) n).mul ((betaincSeries a b x ha hb hx0 hx1).enclosure n)

/-- The enclosures `betaincProduct a b x` converge to `I_x (a, b)`, for `0 < x < 1`. -/
theorem converges_betaincProduct {a b x : ℚ} (ha : 0 < a) (hb : 0 < b) (hx0 : 0 < x)
    (hx1 : x < 1) :
    Converges (betaincProduct a b x ha hb hx0.le hx1)
      (Numerics.betainc (a : ℝ) (b : ℝ) (x : ℝ)) := by
  have hareal : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbreal : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hx0real : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx0
  have hx1real : (x : ℝ) < 1 := by exact_mod_cast hx1
  have hsum := Numerics.hasSum_betaincTerm hareal hbreal hx0real hx1real
  have h := (converges_betaincExponent ha hb hx0 hx1).exp.mul
    (converges_betaincSeries ha hb hx0 hx1 hsum)
  rw [← Numerics.betainc_eq_exp_mul hareal hbreal hx0real hx1real hsum] at h
  exact h

/-- Enclosures of `I_x (a, b)` at rationals `a > 0`, `b > 0` and `0 < x < 1`: the product of the
series at `x` for `x ≤ 1 / 2`, and one minus the product for `I_{1 - x} (b, a)` otherwise, cut
to `[0, 1]`. -/
def betainc (a b x : ℚ) (ha : 0 < a) (hb : 0 < b) (hx0 : 0 < x) (hx1 : x < 1) (n : ℕ) :
    RationalInterval :=
  (if x ≤ 1 / 2 then betaincProduct a b x ha hb hx0.le hx1 n
    else (point 1).sub
      (betaincProduct b a (1 - x) hb ha (sub_nonneg.mpr hx1.le) (by linarith) n)).clamp 0 1

/--
**The enclosures of the incomplete beta function converge.** At rationals `a > 0`, `b > 0` and
`0 < x < 1`, the enclosures `Enclosure.betainc a b x` contain `Numerics.betainc a b x`, and
their endpoints tend to it.
-/
theorem converges_betainc {a b x : ℚ} (ha : 0 < a) (hb : 0 < b) (hx0 : 0 < x) (hx1 : x < 1) :
    Converges (betainc a b x ha hb hx0 hx1) (Numerics.betainc (a : ℝ) (b : ℝ) (x : ℝ)) := by
  have hareal : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbreal : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hx0real : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx0.le
  have hx1real : (x : ℝ) ≤ 1 := by exact_mod_cast hx1.le
  have hlower := Numerics.betainc_nonneg hareal hbreal hx0real hx1real
  have hupper := Numerics.betainc_le_one hareal hbreal hx0real hx1real
  unfold betainc
  by_cases hhalf : x ≤ 1 / 2
  · simp only [hhalf, ↓reduceIte]
    exact (converges_betaincProduct ha hb hx0 hx1).clamp (by simpa using hlower)
      (by simpa using hupper)
  · simp only [hhalf, ↓reduceIte]
    have h := (Converges.const 1).sub
      (converges_betaincProduct hb ha (x := 1 - x) (by linarith) (by linarith))
    have hvalue : ((1 : ℚ) : ℝ) - Numerics.betainc (b : ℝ) (a : ℝ) ((1 - x : ℚ) : ℝ) =
        Numerics.betainc (a : ℝ) (b : ℝ) (x : ℝ) := by
      have hreflect := Numerics.betainc_add_betainc hareal hbreal hx0real hx1real
      push_cast
      linarith
    rw [hvalue] at h
    exact h.clamp (by simpa using hlower) (by simpa using hupper)

/-- The enclosures of `I_x (a, b)` stay within `[0, 1]`. -/
theorem betainc_bounds (a b x : ℚ) (ha : 0 < a) (hb : 0 < b) (hx0 : 0 < x) (hx1 : x < 1)
    (n : ℕ) :
    0 ≤ (betainc a b x ha hb hx0 hx1 n).lo ∧ (betainc a b x ha hb hx0 hx1 n).hi ≤ 1 :=
  clamp_bounds 0 1 _

/-! ## The exact value at whole-number parameters -/

/-- With the ratios `(m + j) y / (j + 1)` for a whole number `m ≥ 1`, `Taylor.ratioSum` adds
the terms `C(m - 1 + k, k) y ^ k` for `k < n`. -/
private theorem ratioSum_choose {m : ℕ} (hm : 0 < m) (y : ℚ) (n : ℕ) :
    Taylor.ratioSum (fun _ => 1) (fun j => ((m + j : ℕ) : ℚ) * y / ((j + 1 : ℕ) : ℚ)) n =
      ∑ k ∈ Finset.range n, ((m - 1 + k).choose k : ℚ) * y ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hprod (k : ℕ) :
      ∏ j ∈ Finset.range k, (((m + 1 + j : ℕ) : ℚ) * y / ((j + 1 : ℕ) : ℚ)) =
        ((m + k).choose k : ℚ) * y ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih]
      have h : ((m + k + 1 : ℕ) : ℚ) * (m + k).choose k =
          (m + k + 1).choose (k + 1) * (k + 1 : ℕ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq (m + k) k
      rw [show m + (k + 1) = m + k + 1 by omega, show m + 1 + k = m + k + 1 by omega]
      field_simp
      push_cast at h ⊢
      linear_combination y ^ k * y * h
  rw [Taylor.ratioSum_eq_sum, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun k _ => by rw [hprod, mul_one]

/-- `I_x (m, n)` at whole numbers `m ≥ 1` and `n ≥ 1` and a rational `0 ≤ x ≤ 1`, as a
rational: `x ^ m ∑_{k < n} C(m - 1 + k, k) (1 - x) ^ k` for `n ≤ m`, and one minus that sum for
`I_{1 - x} (n, m)` otherwise, so that it adds `min m n` terms (`betaincNat_eq`). The sums are
`Taylor.ratioSum`, with the term ratios `(m + j) (1 - x) / (j + 1)` and `(n + j) x / (j + 1)`. -/
def betaincNat (m n : ℕ) (x : ℚ) : ℚ :=
  if n ≤ m then
    x ^ m * Taylor.ratioSum (fun _ => 1)
      (fun j => ((m + j : ℕ) : ℚ) * (1 - x) / ((j + 1 : ℕ) : ℚ)) n
  else
    1 - (1 - x) ^ n * Taylor.ratioSum (fun _ => 1)
      (fun j => ((n + j : ℕ) : ℚ) * x / ((j + 1 : ℕ) : ℚ)) m

/--
**The exact value of the incomplete beta function at whole-number parameters.** At whole
numbers `m ≥ 1` and `n ≥ 1` and a rational `0 ≤ x ≤ 1`, `betaincNat m n x` is
`Numerics.betainc m n x = I_x (m, n)`.
-/
theorem betaincNat_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (betaincNat m n x : ℝ) = Numerics.betainc m n x := by
  unfold betaincNat
  split_ifs with hle
  · rw [ratioSum_choose hm, Numerics.betainc_natCast hm hn]
    push_cast
    rfl
  · have hreflect := Numerics.betainc_add_betainc (a := (m : ℝ)) (b := (n : ℝ)) (x := (x : ℝ))
      (by exact_mod_cast hm) (by exact_mod_cast hn) (by exact_mod_cast hx0)
      (by exact_mod_cast hx1)
    rw [Numerics.betainc_natCast hn hm] at hreflect
    simp only [sub_sub_cancel] at hreflect
    rw [ratioSum_choose hn]
    push_cast
    linarith

end FloatLib.Numerics.Enclosure
