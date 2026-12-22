/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/
module

public import FloatLib.Floats.Formats.DecimalInterchange.Cohort.Optimal
public import FloatLib.Floats.Formats.DecimalInterchange.Projection.Zero

/-!
# Preferred cohorts of exact decimal results

An exact result can usually be written several ways, like `1.20` and `1.2`, and IEEE 754 prefers
one of them. For every representable exact magnitude, projection selects the valid cohort member
whose quantum exponent is closest to the requested preferred exponent. The theorem compares the
returned datum with every valid representation of that magnitude, representations with a
different coefficient included.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange

/-- Exact projection chooses the exponent closest to the preferred exponent over the whole cohort.
The input coefficient and quantum need not be valid themselves, as long as some valid
representation `(e, t)` of the same value exists. -/
theorem projectMagnitude_quantum_closest (f : Format) (mode : RoundingMode) (s : Bool)
    (c : Nat) (q preferred : Int) (d : Nat) (r : Int)
    (hout : (projectMagnitude f mode s ((c : ℚ) * (10 : ℚ) ^ q) preferred).value =
      .finite s d r)
    (e : Nat) (t : Int) (he : (Datum.finite s e t).Valid f)
    (hvalue : (c : ℚ) * (10 : ℚ) ^ q = (e : ℚ) * (10 : ℚ) ^ t) :
    |preferred - r| ≤ |preferred - t| := by
  rw [hvalue] at hout
  let x := (e : ℚ) * (10 : ℚ) ^ t
  let pair := roundedPair f mode s x
  have hq : pair.2 ≤ f.maxQuantum :=
    (roundedPair_quantum_le_of_valid f mode s e t he).trans
      ((Datum.valid_quantum_iff ..).mp he).2.2
  have hv : (pair.1 : ℚ) * (10 : ℚ) ^ pair.2 = x :=
    roundedPair_exact_value f mode s e t he
  have hminimal : ∀ (a : Nat) (b : Int), a < f.coefficientBound →
      f.minQuantum ≤ b → b ≤ f.maxQuantum →
      (pair.1 : ℚ) * (10 : ℚ) ^ pair.2 = (a : ℚ) * (10 : ℚ) ^ b → pair.2 ≤ b := by
    intro a b ha hbmin _ hab
    exact roundedPair_quantum_minimal_of_exact f mode s x a b ha hbmin (hv.symm.trans hab)
  change (projectMagnitude f mode s x preferred).value = .finite s d r at hout
  simp only [projectMagnitude_eq, show ¬f.maxQuantum < pair.2 from not_lt.mpr hq,
    pair, hv, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hout
  exact preferredCohort_quantum_closest_of_eq f s pair.1 pair.2 preferred hminimal d r hout
    e t he hv

/-- Projecting the value of a datum of the format, with its own quantum exponent as the preferred
one, gives the datum back, in every direction. -/
theorem projectMagnitude_of_valid (f : Format) (mode : RoundingMode) (s : Bool) (c : Nat)
    (q : Int) (h : (Datum.finite s c q).Valid f) :
    (projectMagnitude f mode s ((c : ℚ) * (10 : ℚ) ^ q) q).value = .finite s c q := by
  have hrange := (Datum.valid_quantum_iff ..).mp h
  by_cases hc : c = 0
  · subst hc
    rw [Nat.cast_zero, zero_mul, projectMagnitude_zero, Datum.finite.injEq]
    exact ⟨rfl, rfl, by omega⟩
  · have hq := (roundedPair_quantum_le_of_valid f mode s c q h).trans hrange.2.2
    have hv := roundedPair_exact_value f mode s c q h
    obtain ⟨d, r, hout⟩ : ∃ (d : Nat) (r : Int),
        (projectMagnitude f mode s ((c : ℚ) * (10 : ℚ) ^ q) q).value = .finite s d r := by
      simp only [projectMagnitude_eq, not_lt.mpr hq, hv, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, preferredCohort]
      exact ⟨_, _, rfl⟩
    have hclose := projectMagnitude_quantum_closest f mode s c q q d r hout c q h rfl
    have hr : r = q := by
      rw [sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at hclose
      exact hclose.symm
    subst hr
    have hvalue := projectMagnitude_exact f mode s c r r h
    rw [hout, Datum.toRat?_eq, Datum.toRat?_eq, Option.some.injEq, mul_assoc, mul_assoc] at hvalue
    have hsign : (if s then (-1 : ℚ) else 1) ≠ 0 := by cases s <;> norm_num
    have hpow : (10 : ℚ) ^ r ≠ 0 := zpow_ne_zero _ (by norm_num)
    have hd : (d : ℚ) = c := mul_right_cancel₀ hpow (mul_left_cancel₀ hsign hvalue)
    rw [hout, Nat.cast_inj.mp hd]

end FloatLib.Floats.Formats.DecimalInterchange
