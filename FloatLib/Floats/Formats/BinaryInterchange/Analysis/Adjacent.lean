/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Absorption
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Rational
public import FloatLib.Floats.Formats.BinaryInterchange.Operations.Adjacent.Proof.Boundaries
public import FloatLib.Numerics.MixedError.Basic

/-!
# The real values of `nextUp` and `nextDown`

`nextUp` and `nextDown` step through the words of a format. On the reals the same step is the
successor and the predecessor of the grid of the format: for a finite `x` of an IEEE format with
a finite neighbour,

* `toReal (nextUp x) = succ (toReal x)` (`toReal_nextUp`),
* `toReal (nextDown x) = pred (toReal x)` (`toReal_nextDown`).

Both zeros step to the least subnormal of the matching sign, and the negative least subnormal
steps up to a zero, which is what `succ` and `pred` do at `0` and next to it.

The neighbour is finite unless the step leaves the finite range: `nextUp x` is finite when
`toReal x` is below the largest finite value, and `nextDown x` when it is above its negation
(`isFinite_nextUp_of_lt`, `isFinite_nextDown_of_lt`, in every encoding).

For an error analysis the step is a perturbation of at most one ulp
(`abs_toReal_nextUp_sub_le`, `abs_toReal_nextDown_sub_le`), that is, relative error `2 u` and
absolute error `2 η` (`nextUp_rounding`, `nextDown_rounding`).

`exists_isFinite_toReal_eq` is the fact behind the two equalities: in an IEEE format every grid
point within the largest finite value is the value of a finite word.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Floats.Formats FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics (binaryRadix MixedError)

variable {fmt : FloatFormat}

/-! ## Grid points are words -/

/--
**Every grid point in range is a word.** In an IEEE format, a real of the grid of `fmt` whose
magnitude is at most the largest finite value is the real value of a finite word.
-/
theorem exists_isFinite_toReal_eq (hfmt : fmt.isIEEE = true) {r : ℝ}
    (hr : GenericRepresentable binaryRadix (fexpOf fmt) r)
    (hbound : |r| ≤ toReal (posMaxFinite fmt)) :
    ∃ x : Model fmt, isFinite x = true ∧ toReal x = r := by
  obtain ⟨n, hn⟩ := exists_int_mul_bpow_cexp_of_generic hr
  have hcast : r = ((n * (2 : ℚ) ^ cexp binaryRadix (fexpOf fmt) r : ℚ) : ℝ) :=
    hn.trans (by simp [Flocq.bpow, binaryRadix, Numerics.Radix.toReal])
  generalize (n : ℚ) * (2 : ℚ) ^ cexp binaryRadix (fexpOf fmt) r = q at hcast
  have hfinite : isFinite (ofRat fmt q) = true := isFinite_ofRat q hfmt (hcast ▸ hbound)
  refine ⟨ofRat fmt q, hfinite, ?_⟩
  rw [toReal_ofRat_eq_roundAt q hfmt hfinite, ← hcast, roundAt_eq_round]
  exact round_preserves_generic _ _ hr

/-- On the grid of a format the successor is strictly above, at zero too. -/
private theorem lt_succ_grid (t : ℝ) : t < succ (β := binaryRadix) (fexp := fexpOf fmt) t := by
  by_cases ht : t = 0
  · subst ht
    rw [succ_eq_add_ulpAt fmt le_rfl, zero_add, ulpAt_zero]
    exact bpow.pos _ _
  · exact lt_succ ht

/-- On the grid of a format the predecessor is strictly below, at zero too. -/
private theorem pred_lt_grid (t : ℝ) : pred (β := binaryRadix) (fexp := fexpOf fmt) t < t := by
  have h := lt_succ_grid (fmt := fmt) (-t)
  rw [pred]
  linarith

/--
Two finite words with no value strictly between them are neighbours on the grid: the upper one
is the successor of the lower, and the lower one the predecessor of the upper.
-/
private theorem neighbours_of_no_value_between (hfmt : fmt.isIEEE = true) {x y : Model fmt}
    (hx : isFinite x = true) (hy : isFinite y = true) (hlt : toReal x < toReal y)
    (hnone : ¬ ∃ z : Model fmt, isNaN z = false ∧ toEReal x < toEReal z ∧
      toEReal z < toEReal y) :
    toReal y = succ (β := binaryRadix) (fexp := fexpOf fmt) (toReal x) ∧
      toReal x = pred (β := binaryRadix) (fexp := fexpOf fmt) (toReal y) := by
  have hxgrid := toReal_genericFormat_of_isFinite x hx
  have hygrid := toReal_genericFormat_of_isFinite y hy
  have hxbound := abs_le.mp (abs_toReal_le_posMaxFinite_of_isFinite x hx)
  have hybound := abs_le.mp (abs_toReal_le_posMaxFinite_of_isFinite y hy)
  -- A grid point strictly between the two values would be a word strictly between the two.
  have hbetween : ∀ r : ℝ, GenericRepresentable binaryRadix (fexpOf fmt) r →
      toReal x < r → r < toReal y → False := by
    intro r hr hxr hry
    obtain ⟨z, hz, hzreal⟩ := exists_isFinite_toReal_eq hfmt hr
      (abs_le.mpr ⟨by linarith, by linarith⟩)
    refine hnone ⟨z, isNaN_eq_false_of_isFinite_eq_true z hz, ?_, ?_⟩
    · rw [toEReal_eq_coe_toReal_of_isFinite x hx, toEReal_eq_coe_toReal_of_isFinite z hz, hzreal]
      exact EReal.coe_lt_coe_iff.mpr hxr
    · rw [toEReal_eq_coe_toReal_of_isFinite z hz, toEReal_eq_coe_toReal_of_isFinite y hy, hzreal]
      exact EReal.coe_lt_coe_iff.mpr hry
  constructor
  · refine le_antisymm ?_ (succ_le_of_lt hxgrid hygrid hlt)
    by_contra hgap
    exact hbetween _ (genericRepresentable_succ hxgrid) (lt_succ_grid _) (not_le.mp hgap)
  · refine le_antisymm (le_pred_of_lt hxgrid hygrid hlt) ?_
    by_contra hgap
    exact hbetween _ (genericRepresentable_pred hygrid) (not_le.mp hgap) (pred_lt_grid _)

/-! ## When the neighbour is finite -/

/--
`nextUp` of a finite value below the largest finite value is finite, in every encoding.
-/
theorem isFinite_nextUp_of_lt {x : Model fmt} (hx : isFinite x = true)
    (hlt : toReal x < toReal (posMaxFinite fmt)) : isFinite (nextUp x) = true := by
  have hnan := isNaN_eq_false_of_isFinite_eq_true x hx
  have hnext : isNaN (nextUp x) = false := by rw [isNaN_nextUp, hnan]
  have hmax := isFinite_posMaxFinite fmt
  by_contra hfinite
  have hinf : isInfinite (nextUp x) = true := by
    by_contra hinf
    exact hfinite (isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false _ hnext
      (Bool.eq_false_of_not_eq_true hinf))
  have hle := toEReal_le_toEReal_nextUp x hnan
  rw [toEReal_eq_coe_toReal_of_isFinite x hx, toEReal_eq_ite, hnext, hinf] at hle
  have htop : toEReal (nextUp x) = ⊤ := by
    rw [toEReal_eq_ite, hnext, hinf]
    cases hsign : signBit (nextUp x)
    · simp
    · simp [hsign] at hle
  refine no_value_between_nextUp x hnan
    ⟨posMaxFinite fmt, isNaN_eq_false_of_isFinite_eq_true _ hmax, ?_, ?_⟩
  · rw [toEReal_eq_coe_toReal_of_isFinite x hx, toEReal_eq_coe_toReal_of_isFinite _ hmax]
    exact EReal.coe_lt_coe_iff.mpr hlt
  · rw [htop, toEReal_eq_coe_toReal_of_isFinite _ hmax]
    exact EReal.coe_lt_top _

/--
`nextDown` of a finite value above the most negative finite value is finite, in every encoding.
-/
theorem isFinite_nextDown_of_lt {x : Model fmt} (hx : isFinite x = true)
    (hlt : -toReal (posMaxFinite fmt) < toReal x) : isFinite (nextDown x) = true := by
  have hnan := isNaN_eq_false_of_isFinite_eq_true x hx
  have hnext : isNaN (nextDown x) = false := by rw [isNaN_nextDown, hnan]
  have hmin : isFinite (negMaxFinite fmt) = true := isFinite_maxFinite fmt true
  have hminReal : toReal (negMaxFinite fmt) = -toReal (posMaxFinite fmt) := by
    rw [negMaxFinite, toReal_maxFinite]
    simp
  by_contra hfinite
  have hinf : isInfinite (nextDown x) = true := by
    by_contra hinf
    exact hfinite (isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false _ hnext
      (Bool.eq_false_of_not_eq_true hinf))
  have hle := toEReal_nextDown_le_toEReal x hnan
  rw [toEReal_eq_coe_toReal_of_isFinite x hx, toEReal_eq_ite, hnext, hinf] at hle
  have hbot : toEReal (nextDown x) = ⊥ := by
    rw [toEReal_eq_ite, hnext, hinf]
    cases hsign : signBit (nextDown x)
    · simp [hsign] at hle
    · simp
  refine no_value_between_nextDown x hnan
    ⟨negMaxFinite fmt, isNaN_eq_false_of_isFinite_eq_true _ hmin, ?_, ?_⟩
  · rw [hbot, toEReal_eq_coe_toReal_of_isFinite _ hmin]
    exact EReal.bot_lt_coe _
  · rw [toEReal_eq_coe_toReal_of_isFinite x hx, toEReal_eq_coe_toReal_of_isFinite _ hmin,
      hminReal]
    exact EReal.coe_lt_coe_iff.mpr hlt

/-! ## The neighbours on the grid -/

/-- In an IEEE format, `nextUp` of a finite value with a finite result is strictly above it. -/
theorem toReal_lt_toReal_nextUp (hfmt : fmt.isIEEE = true) {x : Model fmt}
    (hx : isFinite x = true) (hnext : isFinite (nextUp x) = true) :
    toReal x < toReal (nextUp x) := by
  have h := toEReal_lt_toEReal_nextUp x (isNaN_eq_false_of_isFinite_eq_true x hx)
    (fun hinf => by simp [isInfinite_eq_false_of_isFinite_eq_true x hx] at hinf)
    (fun hno => by simp [FloatFormat.supportsInfinity_eq_true_of_isIEEE fmt hfmt] at hno)
  rwa [toEReal_eq_coe_toReal_of_isFinite x hx, toEReal_eq_coe_toReal_of_isFinite _ hnext,
    EReal.coe_lt_coe_iff] at h

/-- In an IEEE format, `nextDown` of a finite value with a finite result is strictly below it. -/
theorem toReal_nextDown_lt_toReal (hfmt : fmt.isIEEE = true) {x : Model fmt}
    (hx : isFinite x = true) (hnext : isFinite (nextDown x) = true) :
    toReal (nextDown x) < toReal x := by
  have h := toEReal_nextDown_lt_toEReal x (isNaN_eq_false_of_isFinite_eq_true x hx)
    (fun hinf => by simp [isInfinite_eq_false_of_isFinite_eq_true x hx] at hinf)
    (fun hno => by simp [FloatFormat.supportsInfinity_eq_true_of_isIEEE fmt hfmt] at hno)
  rwa [toEReal_eq_coe_toReal_of_isFinite x hx, toEReal_eq_coe_toReal_of_isFinite _ hnext,
    EReal.coe_lt_coe_iff] at h

/--
**`nextUp` is the successor on the grid.** For a finite `x` of an IEEE format whose `nextUp` is
finite, the real value of `nextUp x` is the least grid point above the real value of `x`.
-/
theorem toReal_nextUp (hfmt : fmt.isIEEE = true) {x : Model fmt} (hx : isFinite x = true)
    (hnext : isFinite (nextUp x) = true) :
    toReal (nextUp x) = succ (β := binaryRadix) (fexp := fexpOf fmt) (toReal x) :=
  (neighbours_of_no_value_between hfmt hx hnext (toReal_lt_toReal_nextUp hfmt hx hnext)
    (no_value_between_nextUp x (isNaN_eq_false_of_isFinite_eq_true x hx))).1

/--
**`nextDown` is the predecessor on the grid.** For a finite `x` of an IEEE format whose
`nextDown` is finite, the real value of `nextDown x` is the greatest grid point below the real
value of `x`.
-/
theorem toReal_nextDown (hfmt : fmt.isIEEE = true) {x : Model fmt} (hx : isFinite x = true)
    (hnext : isFinite (nextDown x) = true) :
    toReal (nextDown x) = pred (β := binaryRadix) (fexp := fexpOf fmt) (toReal x) :=
  (neighbours_of_no_value_between hfmt hnext hx (toReal_nextDown_lt_toReal hfmt hx hnext)
    (no_value_between_nextDown x (isNaN_eq_false_of_isFinite_eq_true x hx))).2

/-! ## One step is at most one ulp -/

/-- One ulp is at most `2 u |t| + 2 η`. -/
private theorem ulpAt_le (t : ℝ) :
    ulpAt fmt t ≤ 2 * unitRoundoffAt fmt * |t| + 2 * underflowErrorAt fmt := by
  have h := halfUlpAt_le fmt t
  change ulpAt fmt t / 2 ≤ _ at h
  linarith

/-- `nextUp` moves a finite value of an IEEE format whose `nextUp` is finite by at most one ulp at
that value. -/
theorem abs_toReal_nextUp_sub_le (hfmt : fmt.isIEEE = true) {x : Model fmt}
    (hx : isFinite x = true) (hnext : isFinite (nextUp x) = true) :
    |toReal (nextUp x) - toReal x| ≤ ulpAt fmt (toReal x) := by
  rw [abs_of_pos (sub_pos.mpr (toReal_lt_toReal_nextUp hfmt hx hnext)), toReal_nextUp hfmt hx hnext]
  exact succ_sub_le_ulp _

/-- `nextDown` moves a finite value of an IEEE format whose `nextDown` is finite by at most one ulp
at that value. -/
theorem abs_toReal_nextDown_sub_le (hfmt : fmt.isIEEE = true) {x : Model fmt}
    (hx : isFinite x = true) (hnext : isFinite (nextDown x) = true) :
    |toReal (nextDown x) - toReal x| ≤ ulpAt fmt (toReal x) := by
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (toReal_nextDown_lt_toReal hfmt hx hnext)),
    toReal_nextDown hfmt hx hnext]
  exact sub_pred_le_ulp _

/--
For an IEEE descriptor, a finite `nextUp` of a finite value has relative error `2 u` and absolute
error `2 η` against the value itself: one ulp is at most `2 u |x| + 2 η`.
-/
theorem nextUp_rounding (hfmt : fmt.isIEEE = true) {x : Model fmt} (hx : isFinite x = true)
    (hnext : isFinite (nextUp x) = true) :
    MixedError (toReal (nextUp x)) (toReal x) (2 * unitRoundoffAt fmt)
      (2 * underflowErrorAt fmt) :=
  ⟨by linarith [unitRoundoffAt_pos fmt], by linarith [underflowErrorAt_pos fmt],
    (abs_toReal_nextUp_sub_le hfmt hx hnext).trans (ulpAt_le _)⟩

/--
For an IEEE descriptor, a finite `nextDown` of a finite value has relative error `2 u` and
absolute error `2 η` against the value itself.
-/
theorem nextDown_rounding (hfmt : fmt.isIEEE = true) {x : Model fmt} (hx : isFinite x = true)
    (hnext : isFinite (nextDown x) = true) :
    MixedError (toReal (nextDown x)) (toReal x) (2 * unitRoundoffAt fmt)
      (2 * underflowErrorAt fmt) :=
  ⟨by linarith [unitRoundoffAt_pos fmt], by linarith [underflowErrorAt_pos fmt],
    (abs_toReal_nextDown_sub_le hfmt hx hnext).trans (ulpAt_le _)⟩

end Model
end FloatLib.Floats.Formats.BinaryInterchange
