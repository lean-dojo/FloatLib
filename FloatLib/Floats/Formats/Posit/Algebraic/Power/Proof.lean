/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.Posit.Algebraic.Power.Runtime
public import FloatLib.Floats.Formats.Posit.Algebraic.RationalPower.Proof
public import FloatLib.Floats.Formats.Posit.Semantics.Exact.Proof

/-!
# Exact single-rounding contracts for posit integer powers

These contracts say which exact rational power the posit rounding kernel receives on the finite
domain. Nothing is rounded on the way there, neither inside the exponentiation nor in compound's
addition. A power that `RationalPower.short` does not allow is rounded by `roundRatPower`, which
forms it only for an exponent of magnitude at most the posit width, and `roundRatPower_intCast`
identifies that with rounding the exact power. Zero to a negative power is outside the domain, and
exponent zero gives the constant one on every finite input.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.Posit.Model

variable {format : Format}

/--
In its real domain, rational integer exponentiation is followed by a single rounding.

The domain is everything except zero to a negative power, so it includes exponent zero at a zero
base, where the result is rounded one.
-/
theorem roundIntPower_eq_roundRat (base : Rat) (exponent : Int)
    (hdomain : base ≠ 0 ∨ 0 ≤ exponent) :
    roundIntPower format base exponent = roundRat format (base ^ exponent) := by
  unfold roundIntPower
  by_cases hbase : base = 0
  · subst hbase
    have hexponent : 0 ≤ exponent := hdomain.resolve_left (by simp)
    rw [ite_eq_left rfl, ite_eq_right (not_lt.mpr hexponent)]
    by_cases hzero : exponent = 0
    · subst hzero
      simp
    · rw [ite_eq_right hzero, zero_zpow exponent hzero]
      simp [roundRat]
  · rw [ite_eq_right hbase]
    split
    · rfl
    · exact roundRatPower_intCast base exponent hbase

/-- Zero to a negative integer power has no finite limit. -/
theorem roundIntPower_zero_of_neg (exponent : Int) (hexponent : exponent < 0) :
    roundIntPower format 0 exponent = nar format := by
  simp [roundIntPower, hexponent]

/-- At fixed exponent zero, every finite rational base gives the constant one. -/
@[simp] theorem roundIntPower_exponent_zero (base : Rat) :
    roundIntPower format base 0 = roundRat format 1 := by
  simpa using roundIntPower_eq_roundRat (format := format) base 0 (.inr le_rfl)

/--
Finite integer powers round the exact rational power once, including negative exponents and
exponent zero. Only zero to a negative power is excluded.
-/
theorem powInt_eq_roundRat (value : Model format) {q : Rat} (exponent : Int)
    (hvalue : value.toRat? = some q) (hdomain : q ≠ 0 ∨ 0 ≤ exponent) :
    powInt value exponent = roundRat format (q ^ exponent) := by
  simp only [powInt, hvalue]
  exact roundIntPower_eq_roundRat q exponent hdomain

/--
Compound rounds the exact rational expression `(1 + q) ^ exponent` once, everywhere except at
`q = -1` with a negative exponent.
-/
theorem compound_eq_roundRat (value : Model format) {q : Rat} (exponent : Int)
    (hvalue : value.toRat? = some q) (hdomain : 1 + q ≠ 0 ∨ 0 ≤ exponent) :
    compound value exponent = roundRat format ((1 + q) ^ exponent) := by
  simp only [compound, hvalue]
  exact roundIntPower_eq_roundRat (1 + q) exponent hdomain

/-- Integer powers propagate NaR, including at exponent zero. -/
@[simp] theorem powInt_nar (exponent : Int) : powInt (nar format) exponent = nar format := by
  simp [powInt]

/-- Compound propagates NaR, including at exponent zero. -/
@[simp] theorem compound_nar (exponent : Int) : compound (nar format) exponent = nar format := by
  simp [compound]

/-- A zero base with negative integer exponent produces NaR. -/
theorem powInt_zero_of_neg (exponent : Int) (hexponent : exponent < 0) :
    powInt (zero format) exponent = nar format := by
  simp [powInt, roundIntPower, hexponent]

/-- Every finite input raised to the fixed integer zero produces rounded one. -/
theorem powInt_exponent_zero (value : Model format) {q : Rat}
    (hvalue : value.toRat? = some q) :
    powInt value 0 = roundRat format 1 := by
  simp [powInt, hvalue]

/-- Compound with fixed integer zero is constant one, including at input negative one. -/
theorem compound_exponent_zero (value : Model format) {q : Rat}
    (hvalue : value.toRat? = some q) :
    compound value 0 = roundRat format 1 := by
  simp [compound, hvalue]

/-- Positive integer powers of zero are zero. -/
theorem powInt_zero_of_pos (exponent : Int) (hexponent : 0 < exponent) :
    powInt (zero format) exponent = zero format := by
  simp [powInt, roundIntPower, not_lt.mpr hexponent.le, ne_of_gt hexponent]

/-- Compound is undefined at base `1 + q = 0` and a negative exponent. -/
theorem compound_eq_nar_of_neg_one (value : Model format) (exponent : Int)
    (hvalue : value.toRat? = some (-1)) (hexponent : exponent < 0) :
    compound value exponent = nar format := by
  simp [compound, hvalue, roundIntPower, hexponent]

/-- Positive powers of the zero compound base give zero. -/
theorem compound_eq_zero_of_neg_one (value : Model format) (exponent : Int)
    (hvalue : value.toRat? = some (-1)) (hexponent : 0 < exponent) :
    compound value exponent = zero format := by
  simp [compound, hvalue, roundIntPower, not_lt.mpr hexponent.le, ne_of_gt hexponent]

end FloatLib.Floats.Formats.Posit.Model
