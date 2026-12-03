/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Absorption
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.MixedPrecision

/-!
# Rounding through a wider format

Say you add two binary16 values in binary32 and round the binary32 sum back to binary16. Is that
the binary16 sum? The value was rounded twice, and two roundings to nearest can disagree with
one: the first can land on a midpoint of the narrow grid, and the tie rule then sends it the
wrong way. Here we prove when that cannot happen, for the grids of any two descriptors
`narrow` and `wide`, with precisions `p` and `p'` and least subnormal exponents `q` and `q'`.

## Main statements

* `roundAt_roundAt_of_mem_Icc`: the general tool. If `x` lies between two points of the wide
  grid, and the narrow rounding is constant between them, then rounding `x` through the wide
  grid changes nothing. The wide rounding may be in any direction.
* `roundAt_roundAt_add`, `roundAt_roundAt_sub`: for two points of the narrow grid, when
  `2 * p + 2 ≤ p'` and `q' ≤ q`. Either the sum is a point of the wide grid, or one operand is so
  much smaller than the other that the sum and its wide rounding stay next to the larger one.
* `roundAt_roundAt_mul`: for two points of the narrow grid, when `2 * p ≤ p'` and
  `q' + 2 * p ≤ q`. Either the product is a point of the wide grid, or it is below half the least
  narrow subnormal, where both ways give zero.

The narrow rounding is to nearest, with ties to even or away from zero, and the wide rounding
is any of the six directions. The real grids have no largest value, so these are statements
about rounding, and overflow is a separate matter of the two formats' ranges.

The second premise of the product is needed. With equal exponent ranges the wide grid is too
coarse at the bottom: for `p = 5`, `p' = 12` and least normal exponent `-14` in both, the product
of `19 * 2 ^ -14` and `27 * 2 ^ -14` is `2 ^ -19 + 2 ^ -28`, just above half the narrow subnormal
spacing `2 ^ -18`. It rounds to `2 ^ -18`, but the wide grid has spacing `2 ^ -25` there and
rounds it to the tie `2 ^ -19`, which then goes to zero. `2 * p + 2 ≤ p'` alone, the classical
condition, is therefore not enough for a product in the subnormal range.

## References

* S. A. Figueroa, "When is double rounding innocuous?", SIGNUM Newsletter 30(3), 1995.
  https://doi.org/10.1145/221332.221334
* P. Roux, "Innocuous double rounding of basic arithmetic operations", Journal of Formalized
  Reasoning 7(1), 2014. https://doi.org/10.6092/issn.1972-5787/4359
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Floats.Formats FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics (binaryRadix)

variable {narrow wide : FloatFormat}

/--
**Rounding through a wider grid, between two of its points.** If `x` lies between two points
`lo` and `hi` of the grid of `wide`, and rounding to `narrow` in the direction `outer` gives one
value on all of `[lo, hi]`, then rounding `x` to `wide` first, in any direction, does not change
its rounding to `narrow`: the wide rounding stays in `[lo, hi]`.
-/
theorem roundAt_roundAt_of_mem_Icc (narrow wide : FloatFormat) {lo hi x : ℝ}
    (hlo : GenericRepresentable binaryRadix (fexpOf wide) lo)
    (hhi : GenericRepresentable binaryRadix (fexpOf wide) hi) (hlox : lo ≤ x) (hxhi : x ≤ hi)
    (inner outer : IEEERoundingMode)
    (hconst : ∀ z, lo ≤ z → z ≤ hi → roundAt narrow z outer = roundAt narrow x outer) :
    roundAt narrow (roundAt wide x inner) outer = roundAt narrow x outer := by
  refine hconst _ ?_ ?_
  · rw [roundAt_eq_round]
    exact generic_le_round _ hlo hlox
  · rw [roundAt_eq_round]
    exact round_le_generic _ hhi hxhi

/-- Every real is below `2 ^ p` units of its canonical exponent in magnitude. -/
private theorem abs_lt_bpow_cexp_add (fmt : FloatFormat) (a : ℝ) :
    |a| < bpow (cexp binaryRadix (fexpOf fmt) a + (fmt.fracWidth + 1 : ℕ)) := by
  have hmag : magnitude binaryRadix a - (fmt.fracWidth + 1 : ℕ) ≤
      cexp binaryRadix (fexpOf fmt) a := le_max_left _ _
  exact (abs_lt_bpow_magnitude binaryRadix a).trans_le (bpow_le_bpow_of_le (by omega))

/-- A grid point is at most `2 ^ p - 1` units of its canonical exponent in magnitude: it is an
integer number of them. -/
private theorem abs_le_of_genericFormat (fmt : FloatFormat) {a : ℝ}
    (ha : GenericRepresentable binaryRadix (fexpOf fmt) a) :
    |a| ≤ ((2 : ℝ) ^ (fmt.fracWidth + 1) - 1) * bpow (cexp binaryRadix (fexpOf fmt) a) := by
  obtain ⟨n, hn⟩ := exists_int_mul_bpow_cexp_of_generic ha
  have hlt := abs_lt_bpow_cexp_add fmt a
  rw [bpow_add, bpow_natCast, mul_comm] at hlt
  have hpos := bpow_pos (cexp binaryRadix (fexpOf fmt) a)
  have hnlt : |(n : ℝ)| < (2 : ℝ) ^ (fmt.fracWidth + 1) := by
    have h : |(n : ℝ)| * bpow (cexp binaryRadix (fexpOf fmt) a) <
        (2 : ℝ) ^ (fmt.fracWidth + 1) * bpow (cexp binaryRadix (fexpOf fmt) a) := by
      rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, ← hn]
      exact hlt
    exact lt_of_mul_lt_mul_right h hpos.le
  have hint : |n| + 1 ≤ 2 ^ (fmt.fracWidth + 1) := by
    have h : ((|n| : ℤ) : ℝ) < ((2 ^ (fmt.fracWidth + 1) : ℤ) : ℝ) := by
      push_cast
      exact hnlt
    exact Int.add_one_le_iff.mpr (by exact_mod_cast h)
  have hreal : |(n : ℝ)| ≤ (2 : ℝ) ^ (fmt.fracWidth + 1) - 1 := by
    have h : ((|n| + 1 : ℤ) : ℝ) ≤ ((2 ^ (fmt.fracWidth + 1) : ℤ) : ℝ) := by exact_mod_cast hint
    push_cast at h
    linarith
  calc |a| = |(n : ℝ)| * bpow (cexp binaryRadix (fexpOf fmt) a) := by
        conv_lhs => rw [hn]
        rw [abs_mul, abs_of_pos hpos]
    _ ≤ _ := mul_le_mul_of_nonneg_right hreal hpos.le

/-- For a positive real `x`, `succ x` is `x` plus one unit of its canonical exponent, and
`x - predPos x` is at least half that unit. -/
private theorem gaps_of_pos (fmt : FloatFormat) {x : ℝ} (hx : 0 < x) :
    succ (β := binaryRadix) (fexp := fexpOf fmt) x - x = bpow (cexp binaryRadix (fexpOf fmt) x) ∧
      bpow (cexp binaryRadix (fexpOf fmt) x - 1) ≤
        x - predPos (β := binaryRadix) (fexp := fexpOf fmt) x := by
  refine ⟨?_, ?_⟩
  · rw [succ_eq_of_nonneg hx.le, add_sub_cancel_left, ulp.of_ne_zero _ _ x hx.ne']
  · unfold predPos
    split
    · rw [sub_sub_cancel]
      apply bpow_le_bpow_of_le
      simp only [cexp, fexpOf, fltExp]
      omega
    · rw [sub_sub_cancel, ulp.of_ne_zero _ _ x hx.ne']
      exact bpow_le_bpow_of_le (by omega)

/-- Around a nonzero real both neighbours on the grid are at least half a unit of its canonical
exponent away. -/
private theorem bpow_cexp_sub_one_le_gap (fmt : FloatFormat) {a : ℝ} (ha0 : a ≠ 0) :
    bpow (cexp binaryRadix (fexpOf fmt) a - 1) ≤
        succ (β := binaryRadix) (fexp := fexpOf fmt) a - a ∧
      bpow (cexp binaryRadix (fexpOf fmt) a - 1) ≤
        a - pred (β := binaryRadix) (fexp := fexpOf fmt) a := by
  have hstep := bpow_le_bpow_of_le
    (show cexp binaryRadix (fexpOf fmt) a - 1 ≤ cexp binaryRadix (fexpOf fmt) a by omega)
  rcases lt_or_gt_of_ne ha0 with hneg | hpos
  · obtain ⟨hsucc, hpred⟩ := gaps_of_pos fmt (neg_pos.mpr hneg)
    rw [cexp_neg] at hsucc hpred
    refine ⟨?_, ?_⟩
    · have h : succ (β := binaryRadix) (fexp := fexpOf fmt) a =
          -predPos (β := binaryRadix) (fexp := fexpOf fmt) (-a) := by
        simp [succ, not_le.mpr hneg]
      rw [h]
      linarith
    · rw [pred]
      linarith
  · obtain ⟨hsucc, hpred⟩ := gaps_of_pos fmt hpos
    exact ⟨hsucc ▸ hstep, by rwa [pred_eq_pos]⟩

/-- Rounding to nearest returns a nonzero grid point `a` on every real within `ρ` of it, when
`2 * ρ` is below half a unit of its canonical exponent. -/
private theorem roundAt_eq_of_mem_Icc (fmt : FloatFormat) {a z ρ : ℝ}
    (ha : GenericRepresentable binaryRadix (fexpOf fmt) a) (ha0 : a ≠ 0)
    (hρ : 2 * ρ < bpow (cexp binaryRadix (fexpOf fmt) a - 1)) (hlo : a - ρ ≤ z)
    (hhi : z ≤ a + ρ) {mode : IEEERoundingMode} (hmode : mode = .nearest ∨ mode = .nearestAway) :
    roundAt fmt z mode = a := by
  obtain ⟨hsucc, hpred⟩ := bpow_cexp_sub_one_le_gap fmt ha0
  have h := roundAt_add_eq_of_between fmt (b := z - a) ha (by linarith) (by linarith) hmode
  rwa [add_sub_cancel] at h

/-- The sum of two points of the narrow grid, the one with the larger canonical exponent
nonzero, rounds the same through the wide grid. -/
private theorem roundAt_roundAt_add_of_cexp_le (hprec : 2 * narrow.fracWidth + 3 ≤ wide.fracWidth)
    (hmin : wide.minSubnormalExponent ≤ narrow.minSubnormalExponent) {a b : ℝ}
    (ha : GenericRepresentable binaryRadix (fexpOf narrow) a)
    (hb : GenericRepresentable binaryRadix (fexpOf narrow) b) (ha0 : a ≠ 0)
    (hle : cexp binaryRadix (fexpOf narrow) b ≤ cexp binaryRadix (fexpOf narrow) a)
    (inner : IEEERoundingMode) {outer : IEEERoundingMode}
    (houter : outer = .nearest ∨ outer = .nearestAway) :
    roundAt narrow (roundAt wide (a + b) inner) outer = roundAt narrow (a + b) outer := by
  have hfloor : narrow.minSubnormalExponent ≤ cexp binaryRadix (fexpOf narrow) b :=
    le_max_right _ _
  have hA := abs_le_of_genericFormat narrow ha
  have hB := abs_le_of_genericFormat narrow hb
  have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ (narrow.fracWidth + 1) := one_le_pow₀ (by norm_num)
  generalize hca : cexp binaryRadix (fexpOf narrow) a = ca at hle hA
  generalize hcb : cexp binaryRadix (fexpOf narrow) b = cb at hle hB hfloor
  by_cases hd : ca ≤ cb + ((narrow.fracWidth + 1 : ℕ) + 1)
  · -- The two operands are close: the sum is a point of the wide grid.
    have hx : GenericRepresentable binaryRadix (fexpOf wide) (a + b) := by
      by_cases hx0 : a + b = 0
      · rw [hx0]
        exact genericRepresentable_zero
      obtain ⟨m, hm⟩ := exists_int_mul_bpow_of_le_cexp ha (hca ▸ hle)
      obtain ⟨n, hn⟩ := exists_int_mul_bpow_cexp_of_generic hb
      rw [hcb] at hn
      apply genericRepresentable_of_toReal_of_cexp_le
        (⟨m + n, cb⟩ : FloatRep binaryRadix)
      · change a + b = ((m + n : ℤ) : ℝ) * bpow cb
        push_cast
        rw [add_mul, ← hm, ← hn]
      · have hmag : magnitude binaryRadix (a + b) ≤
            cb + (2 * (narrow.fracWidth + 1 : ℕ) + 2) := by
          apply magnitude_le_of_abs_lt_bpow _ _ _ hx0
          have hla := abs_lt_bpow_cexp_add narrow a
          have hlb := abs_lt_bpow_cexp_add narrow b
          rw [hca] at hla
          rw [hcb] at hlb
          have hua : bpow (ca + (narrow.fracWidth + 1 : ℕ)) ≤
              bpow (cb + (2 * (narrow.fracWidth + 1 : ℕ) + 1)) :=
            bpow_le_bpow_of_le (by omega)
          have hub : bpow (cb + (narrow.fracWidth + 1 : ℕ)) ≤
              bpow (cb + (2 * (narrow.fracWidth + 1 : ℕ) + 1)) :=
            bpow_le_bpow_of_le (by omega)
          have hdouble : bpow (cb + (2 * (narrow.fracWidth + 1 : ℕ) + 2)) =
              bpow (cb + (2 * (narrow.fracWidth + 1 : ℕ) + 1)) * 2 := by
            rw [← bpow_one, ← bpow_add]
            congr 1
            ring
          calc |a + b| ≤ |a| + |b| := abs_add_le a b
            _ < bpow (cb + (2 * (narrow.fracWidth + 1 : ℕ) + 1)) * 2 := by linarith
            _ = _ := hdouble.symm
        change max (magnitude binaryRadix (a + b) - ((wide.fracWidth + 1 : ℕ) : ℤ))
          wide.minSubnormalExponent ≤ cb
        refine max_le ?_ (hmin.trans hfloor)
        push_cast at hmag ⊢
        omega
    rw [roundAt_eq_round wide, round_preserves_generic _ _ hx]
  · -- One operand is far below the other: the sum and its wide rounding stay next to `a`.
    obtain ⟨na, hna⟩ : ∃ na : ℤ, a = (na : ℝ) * bpow ca :=
      hca ▸ exists_int_mul_bpow_cexp_of_generic ha
    set e := ca - ((narrow.fracWidth + 1 : ℕ) + 2)
    set ρ := ((2 : ℝ) ^ (narrow.fracWidth + 1) - 1) * bpow e with hρdef
    have hsplit : bpow (ca - 2) = (2 : ℝ) ^ (narrow.fracWidth + 1) * bpow e := by
      rw [← bpow_natCast, ← bpow_add]
      congr 1
      omega
    have hρ : ρ < bpow (ca - 2) := by
      rw [hsplit, hρdef]
      linarith [bpow_pos e]
    have hbρ : |b| ≤ ρ :=
      hB.trans (mul_le_mul_of_nonneg_left (bpow_le_bpow_of_le (by omega)) (by linarith))
    have hhalf : bpow (ca - 1) = bpow (ca - 2) * 2 := by
      rw [← bpow_one, ← bpow_add]
      congr 1
      ring
    have hρ2 : 2 * ρ < bpow (cexp binaryRadix (fexpOf narrow) a - 1) := by
      rw [hca, hhalf]
      linarith
    have hca2 : bpow (ca - 2) ≤ bpow ca := bpow_le_bpow_of_le (by omega)
    have hmem : ∀ k : ℤ, |(k : ℝ)| ≤ (2 : ℝ) ^ (narrow.fracWidth + 1) - 1 →
        GenericRepresentable binaryRadix (fexpOf wide) (a + (k : ℝ) * bpow e) := by
      intro k hk
      by_cases hx0 : a + (k : ℝ) * bpow e = 0
      · rw [hx0]
        exact genericRepresentable_zero
      apply genericRepresentable_of_toReal_of_cexp_le
        (⟨na * 2 ^ (narrow.fracWidth + 1 + 2) + k, e⟩ : FloatRep binaryRadix)
      · change a + (k : ℝ) * bpow e =
          ((na * 2 ^ (narrow.fracWidth + 1 + 2) + k : ℤ) : ℝ) * bpow e
        have hca' : bpow ca = (2 : ℝ) ^ (narrow.fracWidth + 1 + 2) * bpow e := by
          rw [← bpow_natCast, ← bpow_add]
          congr 1
          push_cast
          omega
        push_cast
        rw [hna, hca']
        ring
      · have hmag : magnitude binaryRadix (a + (k : ℝ) * bpow e) ≤
            ca + (narrow.fracWidth + 1 : ℕ) := by
          apply magnitude_le_of_abs_lt_bpow _ _ _ hx0
          have hkρ : |(k : ℝ) * bpow e| ≤ ρ := by
            rw [abs_mul, abs_of_pos (bpow_pos e)]
            exact mul_le_mul_of_nonneg_right hk (bpow_nonneg e)
          have htop : bpow (ca + (narrow.fracWidth + 1 : ℕ)) =
              (2 : ℝ) ^ (narrow.fracWidth + 1) * bpow ca := by
            rw [bpow_add, bpow_natCast, mul_comm]
          calc |a + (k : ℝ) * bpow e| ≤ |a| + |(k : ℝ) * bpow e| := abs_add_le _ _
            _ < (2 : ℝ) ^ (narrow.fracWidth + 1) * bpow ca := by linarith
            _ = _ := htop.symm
        change max (magnitude binaryRadix (a + (k : ℝ) * bpow e) -
          ((wide.fracWidth + 1 : ℕ) : ℤ)) wide.minSubnormalExponent ≤ e
        refine max_le ?_ ?_
        · push_cast at hmag ⊢
          omega
        · omega
    have hint : ((2 ^ (narrow.fracWidth + 1) - 1 : ℤ) : ℝ) =
        (2 : ℝ) ^ (narrow.fracWidth + 1) - 1 := by
      push_cast
      rfl
    have hlo : GenericRepresentable binaryRadix (fexpOf wide) (a - ρ) := by
      have h := hmem (-(2 ^ (narrow.fracWidth + 1) - 1)) (by
        rw [Int.cast_neg, abs_neg, hint, abs_of_nonneg (by linarith)])
      rw [Int.cast_neg, hint] at h
      rwa [hρdef, sub_eq_add_neg, ← neg_mul]
    have hhi : GenericRepresentable binaryRadix (fexpOf wide) (a + ρ) := by
      have h := hmem (2 ^ (narrow.fracWidth + 1) - 1) (by
        rw [hint, abs_of_nonneg (by linarith)])
      rwa [hint] at h
    have hlox : a - ρ ≤ a + b := by linarith [neg_abs_le b]
    have hxhi : a + b ≤ a + ρ := by linarith [le_abs_self b]
    apply roundAt_roundAt_of_mem_Icc narrow wide hlo hhi hlox hxhi
    intro z hz1 hz2
    rw [roundAt_eq_of_mem_Icc narrow ha ha0 hρ2 hz1 hz2 houter,
      roundAt_eq_of_mem_Icc narrow ha ha0 hρ2 hlox hxhi houter]

/--
**A sum rounds the same through a wider format.** For two points `a` and `b` of the grid of
`narrow`, rounding `a + b` to `wide` in any direction and then to `narrow` to nearest (ties to
even or away from zero) is rounding `a + b` to `narrow`, when `wide` has at least `2 * p + 2`
bits of precision for the `p` of `narrow` and its grid reaches at least as far down. The
subnormal range needs no separate premise: a sum of two narrow values is exact there.
-/
theorem roundAt_roundAt_add (hprec : 2 * narrow.fracWidth + 3 ≤ wide.fracWidth)
    (hmin : wide.minSubnormalExponent ≤ narrow.minSubnormalExponent) {a b : ℝ}
    (ha : GenericRepresentable binaryRadix (fexpOf narrow) a)
    (hb : GenericRepresentable binaryRadix (fexpOf narrow) b)
    (inner : IEEERoundingMode) {outer : IEEERoundingMode}
    (houter : outer = .nearest ∨ outer = .nearestAway) :
    roundAt narrow (roundAt wide (a + b) inner) outer = roundAt narrow (a + b) outer := by
  have hexact : ∀ {x : ℝ}, GenericRepresentable binaryRadix (fexpOf narrow) x →
      roundAt narrow (roundAt wide x inner) outer = roundAt narrow x outer := by
    intro x hx
    rw [roundAt_eq_round wide, round_preserves_generic _ _
      (genericFormat_of_gridExtension (by omega) hmin hx)]
  by_cases ha0 : a = 0
  · rw [ha0, zero_add]
    exact hexact hb
  by_cases hb0 : b = 0
  · rw [hb0, add_zero]
    exact hexact ha
  rcases le_total (cexp binaryRadix (fexpOf narrow) b) (cexp binaryRadix (fexpOf narrow) a)
    with hle | hle
  · exact roundAt_roundAt_add_of_cexp_le hprec hmin ha hb ha0 hle inner houter
  · rw [add_comm]
    exact roundAt_roundAt_add_of_cexp_le hprec hmin hb ha hb0 hle inner houter

/-- **A difference rounds the same through a wider format**, under the premises of
`roundAt_roundAt_add`. -/
theorem roundAt_roundAt_sub (hprec : 2 * narrow.fracWidth + 3 ≤ wide.fracWidth)
    (hmin : wide.minSubnormalExponent ≤ narrow.minSubnormalExponent) {a b : ℝ}
    (ha : GenericRepresentable binaryRadix (fexpOf narrow) a)
    (hb : GenericRepresentable binaryRadix (fexpOf narrow) b)
    (inner : IEEERoundingMode) {outer : IEEERoundingMode}
    (houter : outer = .nearest ∨ outer = .nearestAway) :
    roundAt narrow (roundAt wide (a - b) inner) outer = roundAt narrow (a - b) outer := by
  rw [sub_eq_add_neg]
  exact roundAt_roundAt_add hprec hmin ha (genericRepresentable_neg b hb) inner houter

/--
**A product rounds the same through a wider format.** For two points `a` and `b` of the grid of
`narrow`, rounding `a * b` to `wide` in any direction and then to `narrow` to nearest (ties to
even or away from zero) is rounding `a * b` to `narrow`, when `wide` has at least `2 * p` bits of
precision for the `p` of `narrow` and its least subnormal exponent is at least `2 * p` below
that of `narrow`. Then a product that is not a point of the wide grid is below half the least
narrow subnormal, and so is its wide rounding.
-/
theorem roundAt_roundAt_mul (hprec : 2 * narrow.fracWidth + 1 ≤ wide.fracWidth)
    (hmin : wide.minSubnormalExponent + 2 * ((narrow.fracWidth + 1 : ℕ) : ℤ) ≤
      narrow.minSubnormalExponent) {a b : ℝ}
    (ha : GenericRepresentable binaryRadix (fexpOf narrow) a)
    (hb : GenericRepresentable binaryRadix (fexpOf narrow) b)
    (inner : IEEERoundingMode) {outer : IEEERoundingMode}
    (houter : outer = .nearest ∨ outer = .nearestAway) :
    roundAt narrow (roundAt wide (a * b) inner) outer = roundAt narrow (a * b) outer := by
  by_cases hexact : wide.minSubnormalExponent ≤
      cexp binaryRadix (fexpOf narrow) a + cexp binaryRadix (fexpOf narrow) b
  · have hx := genericFormat_mul_of_precision (dst := wide) ha hb (by omega) hexact
    rw [roundAt_eq_round wide, round_preserves_generic _ _ hx]
  · have hA := abs_le_of_genericFormat narrow ha
    have hB := (abs_lt_bpow_cexp_add narrow b).le
    have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ (narrow.fracWidth + 1) := one_le_pow₀ (by norm_num)
    generalize cexp binaryRadix (fexpOf narrow) a = ca at hexact hA
    generalize cexp binaryRadix (fexpOf narrow) b = cb at hexact hB
    set e := wide.minSubnormalExponent + (narrow.fracWidth + 1 : ℕ) - 1
    set τ := ((2 : ℝ) ^ (narrow.fracWidth + 1) - 1) * bpow e with hτdef
    have hτ0 : 0 ≤ τ := mul_nonneg (by linarith) (bpow_nonneg e)
    have htop : bpow (e + (narrow.fracWidth + 1 : ℕ)) =
        (2 : ℝ) ^ (narrow.fracWidth + 1) * bpow e := by
      rw [bpow_add, bpow_natCast, mul_comm]
    have hτlt : τ < bpow (e + (narrow.fracWidth + 1 : ℕ)) := by
      rw [htop, hτdef]
      linarith [bpow_pos e]
    have hτmem : GenericRepresentable binaryRadix (fexpOf wide) τ := by
      by_cases hτne : τ = 0
      · rw [hτne]
        exact genericRepresentable_zero
      apply genericRepresentable_of_toReal_of_cexp_le
        (⟨2 ^ (narrow.fracWidth + 1) - 1, e⟩ : FloatRep binaryRadix)
      · change τ = ((2 ^ (narrow.fracWidth + 1) - 1 : ℤ) : ℝ) * bpow e
        push_cast
        rfl
      · have hmag : magnitude binaryRadix τ ≤ e + (narrow.fracWidth + 1 : ℕ) :=
          magnitude_le_of_abs_lt_bpow _ _ _ hτne (by rwa [abs_of_nonneg hτ0])
        change max (magnitude binaryRadix τ - ((wide.fracWidth + 1 : ℕ) : ℤ))
          wide.minSubnormalExponent ≤ e
        refine max_le ?_ ?_
        · push_cast at hmag ⊢
          omega
        · omega
    have hprod : |a * b| ≤ τ := by
      rw [abs_mul]
      calc |a| * |b| ≤ (((2 : ℝ) ^ (narrow.fracWidth + 1) - 1) * bpow ca) *
            bpow (cb + (narrow.fracWidth + 1 : ℕ)) :=
          mul_le_mul hA hB (abs_nonneg b) (mul_nonneg (by linarith) (bpow_nonneg ca))
        _ = ((2 : ℝ) ^ (narrow.fracWidth + 1) - 1) *
            bpow (ca + cb + (narrow.fracWidth + 1 : ℕ)) := by
          rw [mul_assoc, ← bpow_add]
          congr 2
          ring
        _ ≤ τ := mul_le_mul_of_nonneg_left (bpow_le_bpow_of_le (by omega)) (by linarith)
    have hτsmall : 2 * τ < bpow narrow.minSubnormalExponent := by
      have hstep : bpow (e + (narrow.fracWidth + 1 : ℕ) + 1) =
          bpow (e + (narrow.fracWidth + 1 : ℕ)) * 2 := by rw [bpow_add, bpow_one]
      have hle : bpow (e + (narrow.fracWidth + 1 : ℕ) + 1) ≤ bpow narrow.minSubnormalExponent :=
        bpow_le_bpow_of_le (by omega)
      linarith
    have hulp : ulp binaryRadix (fexpOf narrow) 0 = bpow narrow.minSubnormalExponent :=
      ulpAt_eq_of_abs_lt_minNormalAt narrow (by simpa using bpow_pos _)
    have hzero : ∀ z, -τ ≤ z → z ≤ τ → roundAt narrow z outer = 0 := by
      intro z hz1 hz2
      have h := roundAt_add_eq_of_between narrow (a := 0) (b := z) genericRepresentable_zero
        (by rw [pred_zero, hulp]; linarith) (by rw [succ_zero, hulp]; linarith) houter
      rwa [zero_add] at h
    apply roundAt_roundAt_of_mem_Icc narrow wide (genericRepresentable_neg τ hτmem) hτmem
      (neg_le_of_abs_le hprod) (le_of_abs_le hprod)
    intro z hz1 hz2
    rw [hzero z hz1 hz2, hzero _ (neg_le_of_abs_le hprod) (le_of_abs_le hprod)]

end Model
end FloatLib.Floats.Formats.BinaryInterchange
