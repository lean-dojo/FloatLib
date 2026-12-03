/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Core
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Bounds

/-!
# The real value of `copySign`

`copySign x y` has the magnitude of `x` and the sign of `y`. On the reals, for a finite `x` of
any format:

* `toReal_copySign`: the value is `|toReal x|`, negated when the sign bit of `y` is set;
* `toReal_copySign_eq_ite`: it is `toReal x` when the two sign bits agree and `-toReal x`
  otherwise;
* `abs_toReal_copySign`: its magnitude is that of `x`, for every `x`.

The sign that counts is the sign bit of `y`, so a negative zero gives a negative result. A format
without signed zeros keeps its zero, whose value is `0` under either sign.

`toReal_nonpos_of_signBit_eq_true` is the sign fact behind them: a set sign bit means a real
value at most zero.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

variable {fmt : FloatFormat}

/-- A value with a set sign bit has a nonpositive real value, whether or not it is finite. -/
theorem toReal_nonpos_of_signBit_eq_true {x : Model fmt} (hsign : signBit x = true) :
    toReal x ≤ 0 := by
  cases hdecode : toDyadic? x with
  | none => simp [toReal_eq, hdecode]
  | some d =>
      have hnegative : d.negative = true :=
        (sign_eq_signBit_of_toDyadic?_some hdecode).trans hsign
      have hreal : toReal x = d.toReal := by
        simp [toReal_eq, hdecode]
      rw [hreal]
      exact Dyadic.toReal_nonpos_of_negative_eq_true hnegative

/-- The magnitude of a real value by its sign bit. -/
private theorem abs_toReal_eq (x : Model fmt) :
    |toReal x| = if signBit x = true then -toReal x else toReal x := by
  cases hsign : signBit x
  · simp [abs_of_nonneg (toReal_nonneg_of_signBit_eq_false hsign)]
  · simp [abs_of_nonpos (toReal_nonpos_of_signBit_eq_true hsign)]

/--
`copySign x y` is `x` or its negation, and it is `x` when the sign bits agree or `x` is a zero.
-/
private theorem copySign_eq_self_or_neg (x y : Model fmt) (hx : isFinite x = true) :
    (copySign x y = x ∧ (signBit x = signBit y ∨ isZero x = true)) ∨
      (copySign x y = neg x ∧ signBit x ≠ signBit y) := by
  have hnan := isNaN_eq_false_of_isFinite_eq_true x hx
  by_cases hsign : signBit x = signBit y
  · exact .inl ⟨copySign_eq_self_of_signBit_eq x y hsign, .inl hsign⟩
  · cases hsigned : fmt.supportsSignedZero
    · rcases Bool.eq_false_or_eq_true (isZero x) with hzero | hzero
      · exact .inl ⟨copySign_eq_self_of_not_supportsSignedZero_of_isZero x y hsigned hzero,
          .inr hzero⟩
      · exact .inr ⟨by simp [copySign, neg, hsigned, hnan, hzero, hsign], hsign⟩
    · exact .inr ⟨by simp [copySign, neg, hsigned, hsign], hsign⟩

/--
**`copySign` takes the magnitude of `x` and the sign bit of `y`.** For a finite `x` of any
format, `toReal (copySign x y)` is `-|toReal x|` when the sign bit of `y` is set and `|toReal x|`
otherwise.
-/
theorem toReal_copySign (x y : Model fmt) (hx : isFinite x = true) :
    toReal (copySign x y) = if signBit y = true then -|toReal x| else |toReal x| := by
  rcases copySign_eq_self_or_neg x y hx with ⟨hcopy, hsign | hzero⟩ | ⟨hcopy, hsign⟩
  · rw [hcopy, abs_toReal_eq, hsign]
    split_ifs <;> simp
  · rw [hcopy, toReal_eq_zero_of_isZero x hzero]
    simp
  · rw [hcopy, toReal_neg x hx, abs_toReal_eq]
    cases hxs : signBit x <;> cases hys : signBit y
    · exact absurd (hxs.trans hys.symm) hsign
    · simp
    · simp
    · exact absurd (hxs.trans hys.symm) hsign

/--
For a finite `x` of any format, `copySign x y` has the real value of `x` when the two sign bits
agree and its negation otherwise.
-/
theorem toReal_copySign_eq_ite (x y : Model fmt) (hx : isFinite x = true) :
    toReal (copySign x y) = if signBit x = signBit y then toReal x else -toReal x := by
  rcases copySign_eq_self_or_neg x y hx with ⟨hcopy, hsign | hzero⟩ | ⟨hcopy, hsign⟩
  · rw [hcopy, ite_eq_left hsign]
  · rw [hcopy, toReal_eq_zero_of_isZero x hzero]
    simp
  · rw [hcopy, toReal_neg x hx, ite_eq_right hsign]

/-- Copying a sign keeps the magnitude of the real value, for every `x`. -/
theorem abs_toReal_copySign (x y : Model fmt) : |toReal (copySign x y)| = |toReal x| := by
  cases hx : isFinite x
  · rw [toReal_eq_zero_of_isFinite_eq_false hx,
      toReal_eq_zero_of_isFinite_eq_false (by rw [isFinite_copySign, hx])]
  · rw [toReal_copySign x y hx]
    split_ifs <;> simp

end Model
end FloatLib.Floats.Formats.BinaryInterchange
