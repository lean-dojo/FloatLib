/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Adjacent

/-!
# Distances in steps of `nextUp`

Accuracy specifications of library functions and of hardware approximations are often stated
as "within `k` steps" of a reference value, that is, at most `k` words of the format apart. This
module measures that distance for the words of one format, for every descriptor:

* `WithinSteps k x y` says that one of `x`, `y` is reached from the other by at most `k`
  applications of `nextUp`. It is reflexive and symmetric (`WithinSteps.refl`,
  `WithinSteps.symm`), and monotone in `k` (`WithinSteps.mono`).
* `toReal_iterate_nextUp_le`: along finite iterates of `nextUp` the real values increase.
* `abs_toReal_iterate_nextUp_sub_le`: `k` steps move a finite value of an IEEE format by at most
  `k` ulps at the larger of its two ends, which generalises `abs_toReal_nextUp_sub_le`;
  `WithinSteps.abs_toReal_sub_le` is the same bound for the relation, for finite ends: the words
  on the way are then finite as well (`isFinite_iterate_nextUp_of_le`).
* `toReal_iterate_nextUp_eq_add`: from a nonnegative value, `k` steps over values with the same
  ulp `u` move by exactly `k * u`.
* `toReal_sub_toReal_nextDown_eq_halfUlpAt`: the binade edge. One step below a power of two
  above the smallest normal value is half an ulp of that power, not a whole one.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Floats.Formats FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics (binaryRadix)

variable {fmt : FloatFormat}

/-! ## The relation -/

/--
**At most `k` steps apart.** `WithinSteps k x y` says that `y` is reached from `x`, or `x` from
`y`, by at most `k` applications of `nextUp`. It is the distance used by accuracy claims stated
in units of the format ("correct to within `k` steps"), whatever the format or the instruction
set the claim comes from.
-/
def WithinSteps (k : ℕ) (x y : Model fmt) : Prop :=
  ∃ j ≤ k, nextUp^[j] x = y ∨ nextUp^[j] y = x

/-- Every word is within `k` steps of itself. -/
theorem WithinSteps.refl (k : ℕ) (x : Model fmt) : WithinSteps k x x :=
  ⟨0, Nat.zero_le k, Or.inl rfl⟩

/-- Being within `k` steps is symmetric. -/
theorem WithinSteps.symm {k : ℕ} {x y : Model fmt} (h : WithinSteps k x y) :
    WithinSteps k y x := by
  obtain ⟨j, hj, h⟩ := h
  exact ⟨j, hj, h.symm⟩

/-- Being within `k` steps is monotone in `k`. -/
theorem WithinSteps.mono {k k' : ℕ} {x y : Model fmt} (h : WithinSteps k x y) (hk : k ≤ k') :
    WithinSteps k' x y := by
  obtain ⟨j, hj, h⟩ := h
  exact ⟨j, hj.trans hk, h⟩

/-- `k` applications of `nextUp` stay within `k` steps. -/
theorem withinSteps_iterate_nextUp (k : ℕ) (x : Model fmt) : WithinSteps k x (nextUp^[k] x) :=
  ⟨k, le_rfl, Or.inl rfl⟩

/-! ## The real values along the steps -/

/-- Along finite iterates of `nextUp` in an IEEE format, the real values increase. -/
theorem toReal_iterate_nextUp_le (hfmt : fmt.isIEEE = true) {x : Model fmt} {j k : ℕ}
    (hjk : j ≤ k) (hfin : ∀ i ≤ k, isFinite (nextUp^[i] x) = true) :
    toReal (nextUp^[j] x) ≤ toReal (nextUp^[k] x) := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine (ih fun i hi => hfin i (by omega)).trans ?_
    rw [Function.iterate_succ_apply']
    have hnext := hfin (k + 1) le_rfl
    rw [Function.iterate_succ_apply'] at hnext
    exact (toReal_lt_toReal_nextUp hfmt (hfin k (by omega)) hnext).le

/--
`k` steps of `nextUp` move by at most `k * M` when the ulp at each value left is at most `M`.
-/
private theorem toReal_iterate_nextUp_sub_le_mul (hfmt : fmt.isIEEE = true) {x : Model fmt}
    {k : ℕ} {M : ℝ} (hfin : ∀ i ≤ k, isFinite (nextUp^[i] x) = true)
    (hM : ∀ i < k, ulpAt fmt (toReal (nextUp^[i] x)) ≤ M) :
    toReal (nextUp^[k] x) - toReal x ≤ k * M := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := abs_le.mp (abs_toReal_nextUp_sub_le hfmt (hfin k (by omega))
      (by simpa only [Function.iterate_succ_apply'] using hfin (k + 1) le_rfl))
    have h := ih (fun i hi => hfin i (by omega)) (fun i hi => hM i (by omega))
    rw [Function.iterate_succ_apply']
    push_cast
    linarith [hM k (by omega)]

/--
**`k` steps are at most `k` ulps.** In an IEEE format, if the first `k` iterates of `nextUp` from
a finite `x` are finite, the `k`-th one is at most `k` ulps from `x`, measured at the larger in
magnitude of the two ends. For `k = 1` this is `abs_toReal_nextUp_sub_le` up to the `max`.
-/
theorem abs_toReal_iterate_nextUp_sub_le (hfmt : fmt.isIEEE = true) {x : Model fmt} {k : ℕ}
    (hfin : ∀ i ≤ k, isFinite (nextUp^[i] x) = true) :
    |toReal (nextUp^[k] x) - toReal x| ≤
      k * max (ulpAt fmt (toReal x)) (ulpAt fmt (toReal (nextUp^[k] x))) := by
  have hle : toReal x ≤ toReal (nextUp^[k] x) :=
    toReal_iterate_nextUp_le (j := 0) hfmt (Nat.zero_le k) hfin
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  refine toReal_iterate_nextUp_sub_le_mul hfmt hfin fun i hi => ?_
  have hlo : toReal x ≤ toReal (nextUp^[i] x) :=
    toReal_iterate_nextUp_le (j := 0) hfmt (Nat.zero_le i) fun l hl => hfin l (by omega)
  have hhi : toReal (nextUp^[i] x) ≤ toReal (nextUp^[k] x) :=
    toReal_iterate_nextUp_le hfmt hi.le hfin
  rcases le_total |toReal x| |toReal (nextUp^[k] x)| with habs | habs
  · rw [max_eq_right (ulpAt_mono fmt habs)]
    exact ulpAt_mono fmt ((abs_le_max_abs_abs hlo hhi).trans (max_le habs le_rfl))
  · rw [max_eq_left (ulpAt_mono fmt habs)]
    exact ulpAt_mono fmt ((abs_le_max_abs_abs hlo hhi).trans (max_le le_rfl habs))

/-- Every iterate of `nextUp` of a non-NaN value is non-NaN. -/
private theorem isNaN_iterate_nextUp {x : Model fmt} (hnan : isNaN x = false) (k : ℕ) :
    isNaN (nextUp^[k] x) = false := by
  induction k with
  | zero => exact hnan
  | succ k ih => rw [Function.iterate_succ_apply', isNaN_nextUp, ih]

/-- The iterates of `nextUp` of a non-NaN value increase in the extended reals. -/
private theorem toEReal_iterate_nextUp_le {x : Model fmt} (hnan : isNaN x = false) {j k : ℕ}
    (hjk : j ≤ k) : toEReal (nextUp^[j] x) ≤ toEReal (nextUp^[k] x) := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (toEReal_le_toEReal_nextUp _ (isNaN_iterate_nextUp hnan k))

/--
Between a finite value and a finite iterate of `nextUp` of it, every iterate is finite, in every
encoding.
-/
theorem isFinite_iterate_nextUp_of_le {x : Model fmt} (hx : isFinite x = true) {k : ℕ}
    (hk : isFinite (nextUp^[k] x) = true) {i : ℕ} (hi : i ≤ k) :
    isFinite (nextUp^[i] x) = true := by
  have hnan := isNaN_eq_false_of_isFinite_eq_true x hx
  have hznan := isNaN_iterate_nextUp hnan i
  have hlo := toEReal_iterate_nextUp_le hnan (Nat.zero_le i)
  have hhi := toEReal_iterate_nextUp_le hnan hi
  rw [Function.iterate_zero_apply, toEReal_eq_coe_toReal_of_isFinite x hx] at hlo
  rw [toEReal_eq_coe_toReal_of_isFinite _ hk] at hhi
  by_contra hfin
  have hinf : isInfinite (nextUp^[i] x) = true := by
    by_contra hinf
    exact hfin (isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false _ hznan
      (Bool.eq_false_of_not_eq_true hinf))
  rw [toEReal_eq_ite, hznan, hinf] at hlo hhi
  cases hsign : signBit (nextUp^[i] x)
  · simp [hsign] at hhi
  · simp [hsign] at hlo

/--
Two finite words of an IEEE format within `k` steps are at most `k` ulps apart, measured at the
larger in magnitude of the two.
-/
theorem WithinSteps.abs_toReal_sub_le (hfmt : fmt.isIEEE = true) {k : ℕ} {x y : Model fmt}
    (h : WithinSteps k x y) (hx : isFinite x = true) (hy : isFinite y = true) :
    |toReal y - toReal x| ≤ k * max (ulpAt fmt (toReal x)) (ulpAt fmt (toReal y)) := by
  have hmax : 0 ≤ max (ulpAt fmt (toReal x)) (ulpAt fmt (toReal y)) :=
    le_max_of_le_left (ulp.nonneg _ _ _)
  obtain ⟨j, hj, h | h⟩ := h
  · have hb := abs_toReal_iterate_nextUp_sub_le hfmt
      fun i hi => isFinite_iterate_nextUp_of_le hx (h ▸ hy) hi
    rw [h] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hmax)
  · have hb := abs_toReal_iterate_nextUp_sub_le hfmt
      fun i hi => isFinite_iterate_nextUp_of_le hy (h ▸ hx) hi
    rw [h, abs_sub_comm, max_comm] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hmax)

/--
**`k` steps in one binade are `k` ulps.** In an IEEE format, from a finite `x ≥ 0`, if the first
`k` iterates of `nextUp` are finite and each of the first `k` values has ulp `u`, the `k`-th
iterate is exactly `toReal x + k * u`.
-/
theorem toReal_iterate_nextUp_eq_add (hfmt : fmt.isIEEE = true) {x : Model fmt} {k : ℕ}
    {u : ℝ} (hx : 0 ≤ toReal x) (hfin : ∀ i ≤ k, isFinite (nextUp^[i] x) = true)
    (hu : ∀ i < k, ulpAt fmt (toReal (nextUp^[i] x)) = u) :
    toReal (nextUp^[k] x) = toReal x + k * u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih := ih (fun i hi => hfin i (by omega)) (fun i hi => hu i (by omega))
    have hnext := hfin (k + 1) le_rfl
    rw [Function.iterate_succ_apply'] at hnext ⊢
    have hnonneg : 0 ≤ toReal (nextUp^[k] x) :=
      hx.trans (toReal_iterate_nextUp_le (j := 0) hfmt (Nat.zero_le k)
        fun i hi => hfin i (by omega))
    rw [toReal_nextUp hfmt (hfin k (by omega)) hnext, succ_eq_add_ulpAt fmt hnonneg,
      hu k (by omega), ih]
    push_cast
    ring

/--
**One step below a power of two is half an ulp.** In an IEEE format, for a finite `x` whose value
is a power of two `2 ^ e` above the smallest normal value, with a finite `nextDown`, the step down
is half the ulp at `2 ^ e`, while the step up is a whole one (`succ_eq_add_ulpAt`).
-/
theorem toReal_sub_toReal_nextDown_eq_halfUlpAt (hfmt : fmt.isIEEE = true) {x : Model fmt}
    (hx : isFinite x = true) (hnext : isFinite (nextDown x) = true) {e : ℤ}
    (he : fmt.minNormalExponent < e) (hxe : toReal x = bpow e) :
    toReal x - toReal (nextDown x) = halfUlpAt fmt (toReal x) := by
  rw [toReal_nextDown hfmt hx hnext, hxe]
  exact bpow_sub_pred_eq_halfUlpAt fmt he

end Model
end FloatLib.Floats.Formats.BinaryInterchange
