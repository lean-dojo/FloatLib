/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.HalfUlp
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rounded
public import FloatLib.Floats.Formats.Flocq.Theory.Analysis.Absorption

import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Exact

/-!
# Absorption: when a sum rounds back to one of its operands

If you add something small to a floating-point value `a`, the sum rounds back to `a`. How small
is small enough depends on the side: the sum has to stay strictly within half a gap of `a`, and
the gap below `a` is not always the gap above it. At a power of two the grid is twice as fine
below as above, so the usual "less than half an ulp" is wrong on that side. In binary32 the ulp
of `2 ^ 24` is `2`, and `2 ^ 24 - 3 / 4` rounds to `2 ^ 24 - 1` although `3 / 4 < 1`.

## Main statements

For every descriptor `fmt`, a grid point `a` and a real `b`:

* `roundAt_add_eq_of_between`: both nearest roundings return `a` at `a + b` when
  `pred a - a < 2 * b < succ a - a`, where `pred a` and `succ a` are the neighbours of `a` on the
  grid of `fmt`.
* `roundAt_add_down_eq`, `roundAt_add_up_eq`: toward negative infinity the absorbed addends are
  `0 ≤ b < succ a - a`, toward positive infinity `pred a - a < b ≤ 0`.
* The two gaps: `succ_eq_add_ulpAt` (one ulp above a nonnegative grid point), `ulpAt_bpow` and
  `bpow_sub_pred` (below a power of two above the smallest normal value the gap is half the ulp:
  `bpow_sub_pred_eq_halfUlpAt`).
* `roundAt_bpow_add_eq`: so next to such a power of two, both nearest roundings absorb `b` when
  `-(ulp / 4) < b < ulp / 2`.
* `roundAt_bpow_add_eq_of_le`: with ties to even the two ends are absorbed as well. The tie above
  a power of two goes to the power, whose significand is even (`roundAt_bpow_add_halfUlpAt`), and
  so does the tie below it, where the other neighbour has an odd significand
  (`roundAt_bpow_sub_quarter_ulpAt`).
* `add_eq_left_of_between`: for finite words of an IEEE format, `a + b` is the word `a` under the
  premise of `roundAt_add_eq_of_between`, when `a` is not a zero and the exact sum is within the
  finite range.

At a tie next to a grid point that is not a power of two, the result depends on the parity of its
significand: `Flocq.round_nearestEven_succ_midpoint` is that rule.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Floats.Formats FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics (binaryRadix)

variable (fmt : FloatFormat)

/-! ## The absorbed addends in each direction -/

/--
**Absorption under rounding to nearest.** For a grid point `a` of `fmt` and a real `b` with
`pred a - a < 2 * b < succ a - a`, rounding `a + b` to nearest returns `a`, with ties to even and
with ties away from zero alike: the sum is strictly closer to `a` than to either neighbour.
-/
theorem roundAt_add_eq_of_between {a b : ℝ}
    (ha : GenericRepresentable binaryRadix (fexpOf fmt) a)
    (hlower : pred (β := binaryRadix) (fexp := fexpOf fmt) a - a < 2 * b)
    (hupper : 2 * b < succ (β := binaryRadix) (fexp := fexpOf fmt) a - a)
    {mode : IEEERoundingMode} (hmode : mode = .nearest ∨ mode = .nearestAway) :
    roundAt fmt (a + b) mode = a := by
  rw [roundAt_eq_round]
  rcases hmode with rfl | rfl
  · exact round_toNearest_eq_of_between nearestEven ha (by linarith) (by linarith)
  · exact round_toNearest_eq_of_between (nearestChoice nearestAwayChoice) ha (by linarith)
      (by linarith)

/-- Rounding toward negative infinity absorbs a nonnegative addend below the gap above `a`. -/
theorem roundAt_add_down_eq {a b : ℝ} (ha : GenericRepresentable binaryRadix (fexpOf fmt) a)
    (hlower : 0 ≤ b) (hupper : b < succ (β := binaryRadix) (fexp := fexpOf fmt) a - a) :
    roundAt fmt (a + b) .down = a :=
  round_floor_eq_of_le_of_lt_succ ha (by linarith) (by linarith)

/-- Rounding toward positive infinity absorbs a nonpositive addend above minus the gap below
`a`. -/
theorem roundAt_add_up_eq {a b : ℝ} (ha : GenericRepresentable binaryRadix (fexpOf fmt) a)
    (hlower : pred (β := binaryRadix) (fexp := fexpOf fmt) a - a < b) (hupper : b ≤ 0) :
    roundAt fmt (a + b) .up = a :=
  round_ceil_eq_of_pred_lt_of_le ha (by linarith) (by linarith)

/-! ## The two gaps -/

/-- The successor of a nonnegative real `a` is `a + ulpAt fmt a`. -/
theorem succ_eq_add_ulpAt {a : ℝ} (ha : 0 ≤ a) :
    succ (β := binaryRadix) (fexp := fexpOf fmt) a = a + ulpAt fmt a :=
  succ_eq_of_nonneg ha

/-- A binary power is twice the power below it. -/
private theorem bpow_succ (e : ℤ) : bpow (e + 1) = 2 * bpow e := by
  rw [bpow_add, bpow_one, mul_comm]

/-- The ulp of a power of two: `2 ^ (k - fracWidth)`, or the subnormal spacing below that. -/
theorem ulpAt_bpow (k : ℤ) :
    ulpAt fmt (bpow k) = bpow (max (k - fmt.fracWidth) fmt.minSubnormalExponent) := by
  rw [ulpAt, bpow, ulp_bpow]
  simp only [fexpOf, fltExp]
  congr 2
  ring

/-- Below a power of two the gap is the spacing of the binade under it. -/
theorem bpow_sub_pred (k : ℤ) :
    bpow k - pred (β := binaryRadix) (fexp := fexpOf fmt) (bpow k) =
      bpow (max (k - fmt.fracWidth - 1) fmt.minSubnormalExponent) := by
  rw [bpow, pred_bpow]
  simp only [fexpOf, fltExp]
  rw [sub_sub_cancel]
  congr 2
  ring

/--
**Below a power of two the gap is half the gap above.** For a power of two above the smallest
normal value of `fmt`, the distance to its predecessor is half its ulp, which is the distance to
its successor.
-/
theorem bpow_sub_pred_eq_halfUlpAt {k : ℤ} (hk : fmt.minNormalExponent < k) :
    bpow k - pred (β := binaryRadix) (fexp := fexpOf fmt) (bpow k) = halfUlpAt fmt (bpow k) := by
  have hmin : fmt.minSubnormalExponent ≤ k - fmt.fracWidth - 1 := by
    simp only [FloatFormat.minSubnormalExponent, Int.ofNat_eq_natCast]
    omega
  have hstep : bpow (k - fmt.fracWidth) = 2 * bpow (k - fmt.fracWidth - 1) := by
    rw [← bpow_succ]
    congr 1
    ring
  rw [bpow_sub_pred, halfUlpAt, ulpAt_bpow, max_eq_left hmin, max_eq_left (by omega), hstep]
  exact (mul_div_cancel_left₀ _ two_ne_zero).symm

/--
**Absorption next to a power of two.** For a power of two above the smallest normal value of
`fmt`, both nearest roundings return it at `2 ^ k + b` when `-(ulp / 4) < b < ulp / 2`. The lower
bound is a quarter of an ulp, not half: the grid below a power of two is twice as fine.
-/
theorem roundAt_bpow_add_eq {k : ℤ} (hk : fmt.minNormalExponent < k) {b : ℝ}
    (hlower : -(ulpAt fmt (bpow k) / 4) < b) (hupper : b < ulpAt fmt (bpow k) / 2)
    {mode : IEEERoundingMode} (hmode : mode = .nearest ∨ mode = .nearestAway) :
    roundAt fmt (bpow k + b) mode = bpow k := by
  have hgrid : GenericRepresentable binaryRadix (fexpOf fmt) (bpow k) :=
    genericFormat_bpow fmt (by
      simp only [FloatFormat.minSubnormalExponent, Int.ofNat_eq_natCast]
      omega)
  have hbelow := bpow_sub_pred_eq_halfUlpAt fmt hk
  have habove := succ_eq_add_ulpAt fmt (bpow_nonneg k)
  rw [halfUlpAt] at hbelow
  exact roundAt_add_eq_of_between fmt hgrid (by linarith) (by linarith) hmode

/-! ## Ties at a power of two -/

/-- A binary power is the real power of two. -/
private theorem bpow_eq_zpow (e : ℤ) : bpow e = (2 : ℝ) ^ e := by
  simp [bpow, Flocq.bpow, binaryRadix, Numerics.Radix.toReal]

/-- A normal power of two is a grid point of `fmt`. -/
private theorem genericFormat_bpow_of_minNormal {k : ℤ} (hk : fmt.minNormalExponent ≤ k) :
    GenericRepresentable binaryRadix (fexpOf fmt) (bpow k) :=
  genericFormat_bpow fmt (by
    simp only [FloatFormat.minSubnormalExponent, Int.ofNat_eq_natCast]
    omega)

/--
**The tie above a power of two goes to the power.** For a normal power of two of `fmt`,
nearest-even rounding of `2 ^ k` plus half its ulp returns `2 ^ k`, whose significand is even.
-/
theorem roundAt_bpow_add_halfUlpAt {k : ℤ} (hk : fmt.minNormalExponent ≤ k) :
    roundAt fmt (bpow k + halfUlpAt fmt (bpow k)) = bpow k := by
  have hgrid := genericFormat_bpow_of_minNormal fmt hk
  have hpos : 0 < bpow k := bpow_pos k
  have htie := round_nearestEven_succ_midpoint (β := binaryRadix) (fexp := fexpOf fmt) hpos hgrid
  have hmid : (bpow k + succ (β := binaryRadix) (fexp := fexpOf fmt) (bpow k)) / 2 =
      bpow k + halfUlpAt fmt (bpow k) := by
    rw [succ_eq_add_ulpAt fmt hpos.le, halfUlpAt]
    ring
  have hexp : cexp binaryRadix (fexpOf fmt) (bpow k) = k - fmt.fracWidth := by
    simp only [cexp, bpow, magnitude_bpow, fexpOf, fltExp]
    rw [max_eq_left (by
      simp only [FloatFormat.minSubnormalExponent, Int.ofNat_eq_natCast]
      omega)]
    ring
  have heven : Even ⌊scaledMantissa binaryRadix (fexpOf fmt) (bpow k)⌋ := by
    have hvalue : scaledMantissa binaryRadix (fexpOf fmt) (bpow k) =
        (((2 : ℤ) ^ fmt.fracWidth : ℤ) : ℝ) := by
      rw [scaledMantissa, hexp]
      change bpow k * bpow (-(k - fmt.fracWidth)) = _
      rw [← bpow_add, show k + -(k - (fmt.fracWidth : ℤ)) = (fmt.fracWidth : ℤ) by ring,
        bpow_eq_zpow, zpow_natCast]
      push_cast
      rfl
    rw [hvalue, Int.floor_intCast]
    exact (even_two).pow_of_ne_zero (Nat.pos_iff_ne_zero.mp fmt.fracWidth_pos)
  rw [roundAt, ← hmid, htie, ite_eq_left heven]

/--
**The tie below a power of two goes to the power.** For a power of two above the smallest normal
value of `fmt`, nearest-even rounding of `2 ^ k` minus a quarter of its ulp returns `2 ^ k`: the
other neighbour is the largest value of the binade below, whose significand is odd.
-/
theorem roundAt_bpow_sub_quarter_ulpAt {k : ℤ} (hk : fmt.minNormalExponent < k) :
    roundAt fmt (bpow k - ulpAt fmt (bpow k) / 4) = bpow k := by
  have hgrid := genericFormat_bpow_of_minNormal fmt hk.le
  have hmin : fmt.minSubnormalExponent ≤ k - fmt.fracWidth - 1 := by
    simp only [FloatFormat.minSubnormalExponent, Int.ofNat_eq_natCast]
    omega
  have hulp : ulpAt fmt (bpow k) = 2 * bpow (k - fmt.fracWidth - 1) := by
    rw [ulpAt_bpow, max_eq_left (by omega), ← bpow_succ]
    congr 1
    ring
  have hpred : pred (β := binaryRadix) (fexp := fexpOf fmt) (bpow k) =
      bpow k - bpow (k - fmt.fracWidth - 1) := by
    have h := bpow_sub_pred fmt k
    rw [max_eq_left hmin] at h
    linarith
  have hgap : 0 < bpow (k - fmt.fracWidth - 1) := bpow_pos _
  set x := bpow k - ulpAt fmt (bpow k) / 4 with hx
  have hxval : x = bpow k - bpow (k - fmt.fracWidth - 1) / 2 := by rw [hx, hulp]; ring
  have hfloor := round_floor_eq_pred_of_le_of_lt (β := binaryRadix) (fexp := fexpOf fmt)
    (x := x) hgrid (by rw [hpred, hxval]; linarith) (by rw [hxval]; linarith)
  have hceil := round_ceil_eq_of_pred_lt_of_le (β := binaryRadix) (fexp := fexpOf fmt)
    (x := x) hgrid (by rw [hpred, hxval]; linarith) (by rw [hxval]; linarith)
  have hodd : ¬Even ⌊scaledMantissa binaryRadix (fexpOf fmt) x⌋ := by
    have hsteps : bpow k = (2 : ℝ) ^ (fmt.fracWidth + 1) * bpow (k - fmt.fracWidth - 1) := by
      rw [bpow_eq_zpow, bpow_eq_zpow, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      push_cast
      ring
    have hlow : bpow (k - 1) ≤ x := by
      have hhalf : bpow k = 2 * bpow (k - 1) := by
        rw [← bpow_succ]
        congr 1
        ring
      have hsmall : bpow (k - fmt.fracWidth - 1) ≤ bpow (k - 1) := by
        rw [bpow_eq_zpow, bpow_eq_zpow]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [hxval]
      linarith
    have hmag : magnitude binaryRadix x = k :=
      magnitude_eq_of_bpow_bounds binaryRadix x k
        (by rw [abs_of_pos ((bpow_pos _).trans_le hlow)]; exact hlow)
        (by rw [abs_of_pos ((bpow_pos _).trans_le hlow), hxval]; change _ < bpow k; linarith)
    have hexp : cexp binaryRadix (fexpOf fmt) x = k - fmt.fracWidth - 1 := by
      simp only [cexp, hmag, fexpOf, fltExp]
      rw [max_eq_left (by omega)]
      ring
    have hvalue := hfloor
    simp only [Flocq.round, Flocq.toReal, floorRound] at hvalue
    rw [hexp, hpred, hsteps] at hvalue
    have hmantissa : (⌊scaledMantissa binaryRadix (fexpOf fmt) x⌋ : ℝ) =
        (((2 : ℤ) ^ (fmt.fracWidth + 1) - 1 : ℤ) : ℝ) := by
      push_cast
      apply mul_right_cancel₀ hgap.ne'
      change _ = _ at hvalue
      linarith
    rw [Int.cast_inj.mp hmantissa, Int.not_even_iff_odd]
    exact ⟨2 ^ fmt.fracWidth - 1, by rw [pow_succ]; ring⟩
  rw [roundAt, round_nearestEven_of_midpoint (by rw [hfloor, hceil, hpred]; linarith)
    (by rw [hfloor, hceil, hpred, hxval]; ring), ite_eq_right hodd, hceil]

/--
**Absorption next to a power of two, ties included.** For a power of two above the smallest
normal value of `fmt`, nearest-even rounding returns it at `2 ^ k + b` for every `b` in the
closed interval from minus a quarter of its ulp to half its ulp. Both ties go to `2 ^ k`.
-/
theorem roundAt_bpow_add_eq_of_le {k : ℤ} (hk : fmt.minNormalExponent < k) {b : ℝ}
    (hlower : -(ulpAt fmt (bpow k) / 4) ≤ b) (hupper : b ≤ ulpAt fmt (bpow k) / 2) :
    roundAt fmt (bpow k + b) = bpow k := by
  rcases hlower.lt_or_eq with hlt | heq
  · rcases hupper.lt_or_eq with hlt' | heq'
    · exact roundAt_bpow_add_eq fmt hk hlt hlt' (.inl rfl)
    · rw [heq']
      exact roundAt_bpow_add_halfUlpAt fmt hk.le
  · rw [← heq, ← sub_eq_add_neg]
    exact roundAt_bpow_sub_quarter_ulpAt fmt hk

/-! ## Words -/

/--
**A small addend is absorbed, word for word.** For finite `a` and `b` of an IEEE format with `a`
not a zero, the exact sum within the largest finite value, and
`pred a - a < 2 * b < succ a - a` on the real values, the sum rounded to nearest is the word `a`
itself, with ties to even and with ties away from zero.
-/
theorem add_eq_left_of_between {fmt : FloatFormat} (hfmt : fmt.isIEEE = true) {a b : Model fmt}
    (ha : isFinite a = true) (hb : isFinite b = true) (hzero : toReal a ≠ 0)
    (hbound : |toReal a + toReal b| ≤ toReal (posMaxFinite fmt))
    (hlower : pred (β := binaryRadix) (fexp := fexpOf fmt) (toReal a) - toReal a < 2 * toReal b)
    (hupper : 2 * toReal b < succ (β := binaryRadix) (fexp := fexpOf fmt) (toReal a) - toReal a)
    {mode : IEEERoundingMode} (hmode : mode = .nearest ∨ mode = .nearestAway) :
    add a b (mode := mode) = a := by
  have hsum := (add_finite_roundAt (mode := mode) hfmt ha hb hbound).2
  rw [roundAt_add_eq_of_between fmt (toReal_genericFormat_of_isFinite a ha) hlower hupper hmode]
    at hsum
  exact eq_of_toReal_eq_of_nonzero hsum (by rwa [hsum])

end Model
end FloatLib.Floats.Formats.BinaryInterchange
