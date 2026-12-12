/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Elementary.Image
public import FloatLib.Numerics.Enclosure.Special.Digamma
public import FloatLib.Numerics.SpecialFunctions.Zeta

/-!
# Enclosures of the Hurwitz zeta function

`Enclosure.zeta s q` are rational enclosures of `Numerics.zeta s q = ∑ (i + q) ^ (-s)` at
rationals `1 < s` and `0 < q`: they contain it, enclosure `n` is at most `9 / 2 ^ n` wide
(`zeta_spec`), and so they converge (`converges_zeta`). It is the second function of the
Euler–Maclaurin family, after the digamma function.

The first `count` terms of the series are summed, up to `c = q + count ≥ s + 2 k`, and the rest
is `c ^ (-s)` times a rational factor (`zetaFactor`), within `4 / 6 ^ (2 k)`, for the order
`k = n / 5 + 2` of the precision. The powers `a ^ (-s)` are `exp (-s log a)`, the image of
enclosures of the exponent under `exp` (`Enclosure.rpow`), or the rational power itself when `s`
is an integer. Each is taken as narrow as the sum needs (`rpowWithin`).

* `converges_rpow`: the enclosures of `a ^ t` converge at rationals `a > 0` and `t`.
* `zeta_spec`, `converges_zeta`: the enclosures of `ζ (s, q)`.
-/

@[expose] public section

open scoped Nat

namespace FloatLib.Numerics.Enclosure

open Filter RationalInterval
open scoped Topology

/-! ## Powers with a rational exponent -/

/-- Enclosures of the power `a ^ t` at rationals `a > 0` and `t`: the image of the enclosures
of `t log a` under `exp`, and the power itself for an integer `t`. -/
def rpow (a t : ℚ) (n : ℕ) : RationalInterval :=
  if t.den = 1 then point (a ^ t.num) else expImage (fun m => (log a m).scale t) n

/-- The enclosures of `a ^ t` converge, at rationals `a > 0` and `t`. -/
theorem converges_rpow {a : ℚ} (ha : 0 < a) (t : ℚ) :
    Converges (rpow a t) ((a : ℝ) ^ (t : ℝ)) := by
  have hreal : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  by_cases hden : t.den = 1
  · have hfun : rpow a t = fun _ => point (a ^ t.num) := by
      funext n
      simp only [rpow, hden, ↓reduceIte]
    have hinteger : ((t.num : ℤ) : ℝ) = (t : ℝ) := by
      have h := congrArg (fun r : ℚ => (r : ℝ)) (Rat.intCast_num_of_den_eq_one hden)
      simpa using h
    have h := Converges.const (a ^ t.num)
    rw [Rat.cast_zpow, ← Real.rpow_intCast, hinteger] at h
    rw [hfun]
    exact h
  · have hfun : rpow a t = expImage fun m => (log a m).scale t := by
      funext n
      simp only [rpow, hden, ↓reduceIte]
    have h := ((converges_log ha).scale t).exp
    rw [hfun, Real.rpow_def_of_pos hreal, mul_comm]
    exact h

/-- An enclosure of `a ^ t` that is at most `width` wide: the first one of `rpow a t`, at the
indices `start + 1`, `2 (start + 1)`, and so on. -/
def rpowWithin (a t : ℚ) (ha : 0 < a) (width : ℚ) (hwidth : 0 < width) (start : ℕ) :
    RationalInterval :=
  narrow (rpow a t) width start (exists_width_two_pow_le (converges_rpow ha t) hwidth start)

/-- `rpowWithin` contains `a ^ t`, and it is at most `width` wide. -/
theorem rpowWithin_spec {a : ℚ} (ha : 0 < a) (t : ℚ) {width : ℚ} (hwidth : 0 < width)
    (start : ℕ) :
    (rpowWithin a t ha width hwidth start).Contains ((a : ℝ) ^ (t : ℝ)) ∧
      (rpowWithin a t ha width hwidth start).hi - (rpowWithin a t ha width hwidth start).lo ≤
        width :=
  ⟨contains_narrow (converges_rpow ha t).contains _ _ _, narrow_width_le _ _ _ _⟩

/-! ## Sums of enclosures -/

/-- The sum of the first `n` enclosures of a sequence. -/
def sumRange (terms : ℕ → RationalInterval) : ℕ → RationalInterval
  | 0 => point 0
  | n + 1 => (sumRange terms n).add (terms n)

/-- The sum of enclosures contains the sum of the enclosed reals. -/
theorem contains_sumRange {terms : ℕ → RationalInterval} {values : ℕ → ℝ}
    (h : ∀ i, (terms i).Contains (values i)) (n : ℕ) :
    (sumRange terms n).Contains (∑ i ∈ Finset.range n, values i) := by
  induction n with
  | zero =>
      have hzero := contains_point 0
      rw [Rat.cast_zero] at hzero
      simpa [sumRange] using hzero
  | succ n ih =>
      rw [Finset.sum_range_succ]
      exact contains_add ih (h n)

/-- The sum of `n` enclosures that are at most `width` wide is at most `n width` wide. -/
theorem sumRange_width_le {terms : ℕ → RationalInterval} {width : ℚ}
    (h : ∀ i, (terms i).hi - (terms i).lo ≤ width) (n : ℕ) :
    (sumRange terms n).hi - (sumRange terms n).lo ≤ (n : ℚ) * width := by
  induction n with
  | zero => simp [sumRange, point]
  | succ n ih =>
      rw [sumRange, add_def]
      push_cast
      linarith [h n]

/-- Scaling an enclosure by a rational scales its width by the magnitude of the rational. -/
theorem scale_width (interval : RationalInterval) (factor : ℚ) :
    (interval.scale factor).hi - (interval.scale factor).lo =
      |factor| * (interval.hi - interval.lo) := by
  unfold scale
  split_ifs with hfactor
  · rw [scaleNonnegative_def, abs_of_nonneg hfactor]
    ring
  · rw [scaleNonnegative_def, abs_of_neg (not_le.mp hfactor)]
    simp only [RationalInterval.neg_def, RationalInterval.lo, RationalInterval.hi]
    ring

/-! ## The zeta function -/

/-- The product of a function over a list of the first naturals is its product over the
range. -/
private theorem prod_map_range (g : ℕ → ℚ) (m : ℕ) :
    ((List.range m).map g).prod = ∏ j ∈ Finset.range m, g j := by
  rw [← List.prod_toFinset g List.nodup_range]
  congr 1
  ext j
  simp

/-- The rational factor of the expansion of `ζ (s, c)` at a large `c`:
`c / (s - 1) + 1 / 2 + ∑ j < m, B_{j+2} / (j + 2)! (s)_{j+1} / c ^ (j + 1)`. -/
def zetaFactor (s c : ℚ) (m : ℕ) : ℚ :=
  c / (s - 1) + 1 / 2 +
    ((List.range m).map fun j : ℕ =>
      (bernoulliTable (m + 2)).getD (j + 2) 0 / (((j + 2)! : ℕ) : ℚ) *
        ((List.range (j + 1)).map fun i : ℕ => s + (i : ℚ)).prod / c ^ (j + 1)).sum

/-- The factor, with Mathlib's Bernoulli numbers. -/
theorem zetaFactor_eq (s c : ℚ) (m : ℕ) :
    zetaFactor s c m = c / (s - 1) + 1 / 2 +
      ∑ j ∈ Finset.range m, bernoulli (j + 2) / (((j + 2)! : ℕ) : ℚ) *
        (∏ i ∈ Finset.range (j + 1), (s + (i : ℚ))) / c ^ (j + 1) := by
  rw [zetaFactor, sum_map_range]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [getD_bernoulliTable (by have := Finset.mem_range.mp hj; omega),
    bernoulli_eq_bernoulli'_of_ne_one (by omega), prod_map_range]

/-- The width of each power in the enclosure `n` of `ζ (s, q)` with `count` terms and the order
`k`: `1 / (2 ^ n (count + |factor| + 1))`. -/
def zetaWidth (s q : ℚ) (count k n : ℕ) : ℚ :=
  1 / (2 ^ n * ((count : ℚ) + |zetaFactor s (q + count) (2 * k - 1)| + 1))

/-- The width of the powers is positive. -/
theorem zetaWidth_pos (s q : ℚ) (count k n : ℕ) : 0 < zetaWidth s q count k n := by
  have : 0 ≤ |zetaFactor s (q + count) (2 * k - 1)| := abs_nonneg _
  unfold zetaWidth
  positivity

/-- The index at which the powers are first tried: the precision plus the binary digits of the
number of terms and of the factor. -/
def zetaStart (s q : ℚ) (count k n : ℕ) : ℕ :=
  n + Nat.log2 (count + ⌈|zetaFactor s (q + count) (2 * k - 1)|⌉.toNat + 1) + 6

/--
The enclosure of `ζ (s, q)` from its first `count` terms and the expansion of the order `k` at
`c = q + count`: the sum of the powers `(q + i) ^ (-s)`, plus `c ^ (-s)` times `zetaFactor`,
plus the ball of radius `4 / 6 ^ (2 k)` around zero.
-/
def zetaAt (s q : ℚ) (hq : 0 < q) (count k n : ℕ) : RationalInterval :=
  ((sumRange (fun i => rpowWithin (q + i) (-s) (add_pos_of_pos_of_nonneg hq (Nat.cast_nonneg i))
      (zetaWidth s q count k n) (zetaWidth_pos s q count k n) (zetaStart s q count k n))
    count).add
    ((rpowWithin (q + count) (-s) (add_pos_of_pos_of_nonneg hq (Nat.cast_nonneg count))
      (zetaWidth s q count k n) (zetaWidth_pos s q count k n) (zetaStart s q count k n)).scale
        (zetaFactor s (q + count) (2 * k - 1)))).add
    (around 0 (4 / 6 ^ (2 * k)))

/-- `zetaAt` contains `ζ (s, q)` and is at most `1 / 2 ^ n + 8 / 6 ^ (2 k)` wide, for `1 < s`,
`0 < q`, `k ≥ 1` and `s + 2 k ≤ q + count`. -/
theorem zetaAt_spec {s q : ℚ} (hs : 1 < s) (hq : 0 < q) {count k : ℕ} (hk : k ≠ 0)
    (hc : s + 2 * (k : ℚ) ≤ q + count) (n : ℕ) :
    (zetaAt s q hq count k n).Contains (Numerics.zeta (s : ℝ) (q : ℝ)) ∧
      (zetaAt s q hq count k n).hi - (zetaAt s q hq count k n).lo ≤
        1 / 2 ^ n + 8 / 6 ^ (2 * k) := by
  have hsreal : (1 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hqreal : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hcreal : (s : ℝ) + 2 * (k : ℝ) ≤ ((q + count : ℚ) : ℝ) := by exact_mod_cast hc
  have hterm := fun i : ℕ => rpowWithin_spec (add_pos_of_pos_of_nonneg hq (Nat.cast_nonneg i))
    (-s) (zetaWidth_pos s q count k n) (zetaStart s q count k n)
  have htail := rpowWithin_spec (add_pos_of_pos_of_nonneg hq (Nat.cast_nonneg count)) (-s)
    (zetaWidth_pos s q count k n) (zetaStart s q count k n)
  have hfactor : ((zetaFactor s (q + count) (2 * k - 1) : ℚ) : ℝ) =
      ((q + count : ℚ) : ℝ) / ((s : ℝ) - 1) + 1 / 2 +
        ∑ j ∈ Finset.range (2 * k - 1), (bernoulli (j + 2) : ℝ) / ((j + 2)! : ℝ) *
          (∏ i ∈ Finset.range (j + 1), ((s : ℝ) + (i : ℝ))) / ((q + count : ℚ) : ℝ) ^ (j + 1) := by
    rw [zetaFactor_eq]
    push_cast
    rfl
  have herror := abs_zeta_sub_le hsreal hk hcreal
  rw [← hfactor] at herror
  have hsum : (sumRange (fun i => rpowWithin (q + i) (-s)
      (add_pos_of_pos_of_nonneg hq (Nat.cast_nonneg i)) (zetaWidth s q count k n)
      (zetaWidth_pos s q count k n) (zetaStart s q count k n)) count).Contains
      (∑ i ∈ Finset.range count, ((i : ℝ) + (q : ℝ)) ^ (-(s : ℝ))) := by
    have h := contains_sumRange (fun i => (hterm i).1) count
    have hcongr : ∑ i ∈ Finset.range count, (((q + i : ℚ) : ℝ)) ^ (((-s : ℚ)) : ℝ) =
        ∑ i ∈ Finset.range count, ((i : ℝ) + (q : ℝ)) ^ (-(s : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      rw [add_comm]
    rwa [hcongr] at h
  have hscaled := contains_scale htail.1 (zetaFactor s (q + count) (2 * k - 1))
  have hball : (around 0 (4 / 6 ^ (2 * k))).Contains
      (Numerics.zeta (s : ℝ) ((q + count : ℚ) : ℝ) - ((q + count : ℚ) : ℝ) ^ (-(s : ℝ)) *
        ((zetaFactor s (q + count) (2 * k - 1) : ℚ) : ℝ)) := by
    have hradius : ((4 / 6 ^ (2 * k) : ℚ) : ℝ) = 4 / 6 ^ (2 * k) := by
      push_cast
      rfl
    refine contains_around ?_
    rw [Rat.cast_zero, sub_zero, hradius]
    exact herror
  have hvalue : ∑ i ∈ Finset.range count, ((i : ℝ) + (q : ℝ)) ^ (-(s : ℝ)) +
      ((zetaFactor s (q + count) (2 * k - 1) : ℚ) : ℝ) * ((q + count : ℚ) : ℝ) ^ (((-s : ℚ)) : ℝ) +
      (Numerics.zeta (s : ℝ) ((q + count : ℚ) : ℝ) - ((q + count : ℚ) : ℝ) ^ (-(s : ℝ)) *
        ((zetaFactor s (q + count) (2 * k - 1) : ℚ) : ℝ)) = Numerics.zeta (s : ℝ) (q : ℝ) := by
    rw [Numerics.zeta_eq_sum_add hsreal hqreal count]
    push_cast
    ring
  refine ⟨hvalue ▸ contains_add (contains_add hsum hscaled) hball, ?_⟩
  have hwidthSum := sumRange_width_le (fun i => (hterm i).2) count
  have hwidthTail := htail.2
  have habs := abs_nonneg (zetaFactor s (q + count) (2 * k - 1))
  have hscale := scale_width (rpowWithin (q + count) (-s)
    (add_pos_of_pos_of_nonneg hq (Nat.cast_nonneg count)) (zetaWidth s q count k n)
    (zetaWidth_pos s q count k n) (zetaStart s q count k n))
    (zetaFactor s (q + count) (2 * k - 1))
  have hbudget : ((count : ℚ) + |zetaFactor s (q + count) (2 * k - 1)|) *
      zetaWidth s q count k n ≤ 1 / 2 ^ n := by
    have : (0 : ℚ) < (count : ℚ) + |zetaFactor s (q + count) (2 * k - 1)| + 1 := by
      positivity
    rw [zetaWidth, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (show (0 : ℚ) < 2 by norm_num) n]
  have hscaledWidth : |zetaFactor s (q + count) (2 * k - 1)| *
      ((rpowWithin (q + count) (-s) (add_pos_of_pos_of_nonneg hq (Nat.cast_nonneg count))
        (zetaWidth s q count k n) (zetaWidth_pos s q count k n) (zetaStart s q count k n)).hi -
      (rpowWithin (q + count) (-s) (add_pos_of_pos_of_nonneg hq (Nat.cast_nonneg count))
        (zetaWidth s q count k n) (zetaWidth_pos s q count k n) (zetaStart s q count k n)).lo) ≤
      |zetaFactor s (q + count) (2 * k - 1)| * zetaWidth s q count k n :=
    mul_le_mul_of_nonneg_left hwidthTail habs
  have hexpand : ((count : ℚ) + |zetaFactor s (q + count) (2 * k - 1)|) *
      zetaWidth s q count k n = (count : ℚ) * zetaWidth s q count k n +
        |zetaFactor s (q + count) (2 * k - 1)| * zetaWidth s q count k n := by ring
  have hdouble : (0 : ℚ) + 4 / 6 ^ (2 * k) - (0 - 4 / 6 ^ (2 * k)) = 8 / 6 ^ (2 * k) := by ring
  rw [hexpand] at hbudget
  rw [zetaAt, add_def, add_def, around_def]
  simp only [RationalInterval.lo, RationalInterval.hi]
  linarith

/-- Enclosure `n` of `ζ (s, q)` at rationals `1 < s` and `0 < q`: `zetaAt` with the order
`n / 5 + 2` and as many terms as carry `q` to at least `s + 2 k`. -/
def zeta (s q : ℚ) (hq : 0 < q) (n : ℕ) : RationalInterval :=
  zetaAt s q hq ⌈s + 2 * (digammaOrder n : ℚ) - q⌉.toNat (digammaOrder n) n

/--
**The enclosures of the Hurwitz zeta function are sound and narrow.** At rationals `1 < s` and
`0 < q`, `Enclosure.zeta s q n` contains `Numerics.zeta s q`, and it is at most `9 / 2 ^ n`
wide.
-/
theorem zeta_spec {s q : ℚ} (hs : 1 < s) (hq : 0 < q) (n : ℕ) :
    (zeta s q hq n).Contains (Numerics.zeta (s : ℝ) (q : ℝ)) ∧
      ((zeta s q hq n).hi : ℝ) - ((zeta s q hq n).lo : ℝ) ≤ 9 / 2 ^ n := by
  have hk : digammaOrder n ≠ 0 := by
    rw [digammaOrder]
    omega
  have hceil : s + 2 * (digammaOrder n : ℚ) - q ≤
      (⌈s + 2 * (digammaOrder n : ℚ) - q⌉.toNat : ℚ) := by
    refine (Int.le_ceil _).trans ?_
    exact_mod_cast Int.self_le_toNat _
  have h := zetaAt_spec hs hq hk (count := ⌈s + 2 * (digammaOrder n : ℚ) - q⌉.toNat)
    (by linarith) n
  refine ⟨h.1, ?_⟩
  have hreal := Rat.cast_le (K := ℝ).mpr h.2
  rw [Rat.cast_sub] at hreal
  have horder := two_pow_le_pow_digammaOrder n
  have hpower : (0 : ℝ) < 2 ^ n := by positivity
  have hsix : (6 : ℝ) ^ (2 * digammaOrder n) = 36 ^ digammaOrder n := by
    rw [pow_mul]
    norm_num
  have hremainder : (8 : ℝ) / 6 ^ (2 * digammaOrder n) ≤ 8 / 2 ^ n := by
    rw [hsix]
    exact div_le_div_of_nonneg_left (by norm_num) hpower horder
  have hsplit : (9 : ℝ) / 2 ^ n = 1 / 2 ^ n + 8 / 2 ^ n := by ring
  rw [hsplit]
  refine hreal.trans ?_
  push_cast
  linarith

/--
**The enclosures of the Hurwitz zeta function converge.** At rationals `1 < s` and `0 < q`, the
enclosures `Enclosure.zeta s q` contain `Numerics.zeta s q`, and their endpoints tend to it.
-/
theorem converges_zeta {s q : ℚ} (hs : 1 < s) (hq : 0 < q) :
    Converges (zeta s q hq) (Numerics.zeta (s : ℝ) (q : ℝ)) :=
  converges_of_width_le 9 (zeta_spec hs hq)

end FloatLib.Numerics.Enclosure
