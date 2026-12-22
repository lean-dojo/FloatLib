/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.Flocq.Theory.Analysis.Neighbors
public import FloatLib.Floats.Formats.Flocq.Theory.Rounding.Order

/-!
# Which inputs round to a given representable value

Around a representable value `a` there is a set of reals that a rounding sends back to `a`. Its
ends are set by the neighbours `pred a` and `succ a`, which need not be at the same distance when
`a` is a radix power. In FLX, and in FLT strictly above the least normal power, the spacing below a
power is finer than the spacing above it. In FIX, and in FLT at the least normal power and among the
subnormals, the two are equal, and in FTZ the spacing below the least normal power is coarser.

* Rounding down returns `a` on `[a, succ a)` (`round_floor_eq_of_le_of_lt_succ`).
* Rounding up returns `a` on `(pred a, a]` (`round_ceil_eq_of_pred_lt_of_le`).
* Every rounding to nearest returns `a` strictly between the two midpoints
  `(pred a + a) / 2` and `(a + succ a) / 2`, whatever its tie rule is
  (`round_toNearest_eq_of_between`).

So a perturbation of `a` is absorbed when it is smaller than half the distance to the neighbour
on its side. Half an ULP of `a` is that bound above a positive `a`, and below a radix power only
where the two spacings are equal.

At a midpoint the tie rule decides. `round_nearestEven_of_midpoint` is the rule of nearest-even
rounding between any two neighbours, and `round_nearestEven_succ_midpoint` reads it above a
positive representable value: the tie goes to the value whose integer significand is even.

Neither neighbour is more than one ulp away when the exponent function is monotone
(`succ_sub_le_ulp`, `sub_pred_le_ulp`).

The statements hold for every radix and every valid exponent function. They follow Flocq's
`Core/Ulp.v` (`round_DN_eq`, `round_UP_eq`, `round_N_eq_DN`).
-/

@[expose] public section

namespace FloatLib.Floats.Formats.Flocq

variable {β : Numerics.Radix} {fexp : ℤ → ℤ} [ValidExp fexp]

/-- No representable value lies strictly between the predecessor of a representable value and the
value itself. -/
theorem le_pred_of_lt {x y : ℝ}
    (hxfmt : GenericRepresentable β fexp x) (hyfmt : GenericRepresentable β fexp y)
    (hxy : x < y) : x ≤ pred (β := β) (fexp := fexp) y := by
  have h := succ_le_of_lt (genericRepresentable_neg y hyfmt) (genericRepresentable_neg x hxfmt)
    (neg_lt_neg hxy)
  rw [pred]
  linarith

/-- Rounding down returns a representable value `a` on the whole interval `[a, succ a)`. -/
theorem round_floor_eq_of_le_of_lt_succ {a x : ℝ} (ha : GenericRepresentable β fexp a)
    (hax : a ≤ x) (hxs : x < succ (β := β) (fexp := fexp) a) :
    round (β := β) (fexp := fexp) floorRound x = a := by
  obtain ⟨hr, hrx, -⟩ := round_floor_point (β := β) (fexp := fexp) x
  rcases (generic_le_round (β := β) (fexp := fexp) floorRound ha hax).lt_or_eq with hlt | heq
  · exact absurd ((succ_le_of_lt ha hr hlt).trans hrx) (not_le.mpr hxs)
  · exact heq.symm

/-- Rounding up returns a representable value `a` on the whole interval `(pred a, a]`. -/
theorem round_ceil_eq_of_pred_lt_of_le {a x : ℝ} (ha : GenericRepresentable β fexp a)
    (hpx : pred (β := β) (fexp := fexp) a < x) (hxa : x ≤ a) :
    round (β := β) (fexp := fexp) ceilRound x = a := by
  obtain ⟨hr, hxr, -⟩ := round_ceil_point (β := β) (fexp := fexp) x
  rcases (round_le_generic (β := β) (fexp := fexp) ceilRound ha hxa).lt_or_eq with hlt | heq
  · exact absurd (hxr.trans (le_pred_of_lt hr ha hlt)) (not_le.mpr hpx)
  · exact heq

/--
**Absorption.** Every rounding to nearest returns a representable value `a` at each real strictly
between the midpoint of `pred a` and `a` and the midpoint of `a` and `succ a`. The tie rule
plays no part, since no such real is a midpoint of two representable values.
-/
theorem round_toNearest_eq_of_between (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {a x : ℝ}
    (ha : GenericRepresentable β fexp a)
    (hlower : pred (β := β) (fexp := fexp) a + a < 2 * x)
    (hupper : 2 * x < a + succ (β := β) (fexp := fexp) a) :
    round (β := β) (fexp := fexp) rnd x = a := by
  obtain ⟨hr, hnearest⟩ := round_toNearest_point (β := β) (fexp := fexp) rnd x
  have hbound := hnearest a ha
  rcases lt_trichotomy (round (β := β) (fexp := fexp) rnd x) a with hlt | heq | hgt
  · have hpred := le_pred_of_lt hr ha hlt
    have hleft := neg_abs_le (round (β := β) (fexp := fexp) rnd x - x)
    rcases le_total x a with hxa | hxa
    · rw [abs_of_nonneg (sub_nonneg.mpr hxa)] at hbound
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hxa)] at hbound
      linarith
  · exact heq
  · have hsucc := succ_le_of_lt ha hr hgt
    have hright := le_abs_self (round (β := β) (fexp := fexp) rnd x - x)
    rcases le_total x a with hxa | hxa
    · rw [abs_of_nonneg (sub_nonneg.mpr hxa)] at hbound
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hxa)] at hbound
      linarith

/-! ## Ties -/

/-- Rounding up returns the successor of a representable value `a` on `(a, succ a]`. -/
theorem round_ceil_eq_succ_of_lt_of_le {a x : ℝ} (ha : GenericRepresentable β fexp a)
    (hax : a < x) (hxs : x ≤ succ (β := β) (fexp := fexp) a) :
    round (β := β) (fexp := fexp) ceilRound x = succ (β := β) (fexp := fexp) a := by
  obtain ⟨hr, hxr, -⟩ := round_ceil_point (β := β) (fexp := fexp) x
  exact le_antisymm (round_le_generic ceilRound (genericRepresentable_succ ha) hxs)
    (succ_le_of_lt ha hr (hax.trans_le hxr))

/-- Rounding down returns the predecessor of a representable value `a` on `[pred a, a)`. -/
theorem round_floor_eq_pred_of_le_of_lt {a x : ℝ} (ha : GenericRepresentable β fexp a)
    (hpx : pred (β := β) (fexp := fexp) a ≤ x) (hxa : x < a) :
    round (β := β) (fexp := fexp) floorRound x = pred (β := β) (fexp := fexp) a := by
  obtain ⟨hr, hrx, -⟩ := round_floor_point (β := β) (fexp := fexp) x
  exact le_antisymm (le_pred_of_lt hr ha (hrx.trans_lt hxa))
    (generic_le_round floorRound (genericRepresentable_pred ha) hpx)

/--
**The tie rule.** At the midpoint of its two neighbours, a real that is not representable rounds
to nearest-even to the lower neighbour when the integer significand of that neighbour, taken at
the exponent of the midpoint, is even, and to the upper neighbour otherwise.
-/
theorem round_nearestEven_of_midpoint {x : ℝ}
    (hne : round (β := β) (fexp := fexp) floorRound x ≠
      round (β := β) (fexp := fexp) ceilRound x)
    (hmid : 2 * x = round (β := β) (fexp := fexp) floorRound x +
      round (β := β) (fexp := fexp) ceilRound x) :
    round (β := β) (fexp := fexp) nearestEven x =
      if Even ⌊scaledMantissa β fexp x⌋ then round (β := β) (fexp := fexp) floorRound x
      else round (β := β) (fexp := fexp) ceilRound x := by
  have hpos := bpow.pos β (cexp β fexp x)
  have hx := scaledMantissa_mul_bpow (β := β) (fexp := fexp) x
  simp only [round, toReal, floorRound, ceilRound] at hne hmid ⊢
  generalize scaledMantissa β fexp x = s at hne hmid hx ⊢
  generalize bpow β (cexp β fexp x) = c at hne hmid hx hpos ⊢
  have hceil : ⌈s⌉ = ⌊s⌋ + 1 := by
    have hle := Int.floor_le_ceil s
    have hstep := Int.ceil_le_floor_add_one s
    have hdiff : ⌊s⌋ ≠ ⌈s⌉ := fun h => hne (by rw [h])
    omega
  have hhalf : s - ⌊s⌋ = 1 / 2 := by
    rw [hceil, ← hx] at hmid
    push_cast at hmid
    have hcancel : 2 * s = 2 * (⌊s⌋ : ℝ) + 1 := by
      apply mul_right_cancel₀ hpos.ne'
      linarith
    linarith
  have hnearest : nearestEven s = if Even ⌊s⌋ then ⌊s⌋ else ⌊s⌋ + 1 := by
    simp [nearestEven, hhalf]
  rw [hnearest, hceil]
  split_ifs <;> rfl

/-- A real in `[a, succ a)` above a positive representable value `a` has the exponent of `a`. -/
theorem cexp_eq_of_le_of_lt_succ {a x : ℝ} (hpos : 0 < a) (ha : GenericRepresentable β fexp a)
    (hax : a ≤ x) (hxs : x < succ (β := β) (fexp := fexp) a) :
    cexp β fexp x = cexp β fexp a := by
  have hspec := magnitude_spec β a hpos.ne'
  rw [abs_of_pos hpos] at hspec
  have hmag : magnitude β x = magnitude β a :=
    magnitude_eq_of_bpow_bounds β x (magnitude β a)
      (by rw [abs_of_pos (hpos.trans_le hax)]; exact hspec.1.trans hax)
      (by
        rw [abs_of_pos (hpos.trans_le hax)]
        exact hxs.trans_le (succ_le_magnitude_bpow_of_pos hpos ha))
  rw [cexp, cexp, hmag]

/--
**The tie above a positive representable value.** The midpoint of `a` and `succ a` rounds to
nearest-even to `a` when the integer significand of `a` is even, and to `succ a` otherwise.
-/
theorem round_nearestEven_succ_midpoint {a : ℝ} (hpos : 0 < a)
    (ha : GenericRepresentable β fexp a) :
    round (β := β) (fexp := fexp) nearestEven ((a + succ (β := β) (fexp := fexp) a) / 2) =
      if Even ⌊scaledMantissa β fexp a⌋ then a else succ (β := β) (fexp := fexp) a := by
  have hlt := lt_succ (β := β) (fexp := fexp) hpos.ne'
  have hax : a ≤ (a + succ (β := β) (fexp := fexp) a) / 2 := by linarith
  have hxs : (a + succ (β := β) (fexp := fexp) a) / 2 < succ (β := β) (fexp := fexp) a := by
    linarith
  have hfloor := round_floor_eq_of_le_of_lt_succ ha hax hxs
  have hceil := round_ceil_eq_succ_of_lt_of_le ha (by linarith) hxs.le
  have hmantissa : ⌊scaledMantissa β fexp ((a + succ (β := β) (fexp := fexp) a) / 2)⌋ =
      ⌊scaledMantissa β fexp a⌋ := by
    have hexp := cexp_eq_of_le_of_lt_succ hpos ha hax hxs
    have hscaled : scaledMantissa β fexp a =
        (⌊scaledMantissa β fexp ((a + succ (β := β) (fexp := fexp) a) / 2)⌋ : ℝ) := by
      have hvalue := hfloor
      simp only [round, toReal, floorRound] at hvalue
      rw [hexp] at hvalue
      exact mul_right_cancel₀ (bpow.pos β (cexp β fexp a)).ne'
        ((scaledMantissa_mul_bpow (β := β) (fexp := fexp) a).trans hvalue.symm)
    rw [hscaled, Int.floor_intCast]
  rw [round_nearestEven_of_midpoint (by rw [hfloor, hceil]; exact hlt.ne)
    (by rw [hfloor, hceil]; ring), hfloor, hceil, hmantissa]

/-! ## The gaps to the two neighbours -/

/-- A real is at most one ulp above its predecessor on the positive side. -/
private theorem sub_predPos_le_ulp [MonotoneExp fexp] (x : ℝ) :
    x - predPos (β := β) (fexp := fexp) x ≤ ulp β fexp x := by
  unfold predPos
  split
  · rename_i hpow
    have hx : x ≠ 0 := by
      rw [hpow]
      exact bpow.ne_zero β _
    rw [sub_sub_cancel, ulp.of_ne_zero β fexp x hx, cexp, bpow_le_bpow_iff]
    exact MonotoneExp.monotone _ _ (by omega)
  · rw [sub_sub_cancel]

/--
**The gap above is at most one ulp.** With a monotone exponent function, the successor of a real
is at most one ulp above it. Above a nonnegative real the gap is one ulp, and below zero it is
the spacing of the binade under `|x|`, which can be finer at a radix power.
-/
theorem succ_sub_le_ulp [MonotoneExp fexp] (x : ℝ) :
    succ (β := β) (fexp := fexp) x - x ≤ ulp β fexp x := by
  by_cases hx : 0 ≤ x
  · rw [succ_eq_of_nonneg hx, add_sub_cancel_left]
  · have h := sub_predPos_le_ulp (β := β) (fexp := fexp) (-x)
    rw [ulp_neg] at h
    simp only [succ, hx, ite_false]
    linarith

/-- **The gap below is at most one ulp.** The mirror image of `succ_sub_le_ulp`. -/
theorem sub_pred_le_ulp [MonotoneExp fexp] (x : ℝ) :
    x - pred (β := β) (fexp := fexp) x ≤ ulp β fexp x := by
  have h := succ_sub_le_ulp (β := β) (fexp := fexp) (-x)
  rw [ulp_neg] at h
  rw [pred]
  linarith

end FloatLib.Floats.Formats.Flocq
