/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLib.Tactic.Roundoff.Extension -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Limit.Proof
public import FloatLib.Numerics.Enclosure.Special.Ndtr
public import FloatLib.Numerics.ErrorBound.Algebra
public import FloatLib.Numerics.MixedError.Basic
public import FloatLib.Tactic.Roundoff.Extension

/-!
# The normal distribution function

`Model.ndtr x mode` is the distribution function `Numerics.ndtr` of the standard normal
distribution, Mathlib's `ProbabilityTheory.cdf (gaussianReal 0 1)`, for every binary
`FloatFormat` and every rounding direction. It is a function of `LimitRounding`: the real result
is known by the convergent enclosures `Enclosure.ndtr`, and it is rounded once when an enclosure
decides the rounding.

For an IEEE descriptor and a finite argument:

* `ndtr_eq_roundReal`: a certified result (`ndtrCertified`) is `ndtr x` rounded once in the
  direction `mode`, also where `ndtr x` is far below the least positive number. `ndtr_roundsTo`
  states it as the contract `RoundsTo`.
* `ndtr_finite_rounding`: every result, certified or not, is finite and within
  `u |ndtr x| + 2 η` of `ndtr x`, in every direction.
* `ndtr_rounding`, `abs_toReal_ndtr_sub_le`, `isFinite_ndtr`: those bounds to nearest even, as
  rules that `roundoff` reads. `ndtr_error` and `MixedError.ndtr` propagate the error of a
  computed argument: the function is Lipschitz with the constant `1 / √(2 π)`.

Special values: `ndtr 0 = 1 / 2`, `ndtr (-∞) = +0`, `ndtr (+∞) = 1`, and a NaN gives that NaN
quieted.

Next to `1` an enclosure of `ndtr x` can keep its upper end at `1`, and then it does not decide
a rounding toward zero. A certificate is not promised there, nor needed for the bound.
-/

@[expose] public section

namespace FloatLib.Numerics

/-- The normal distribution function does not amplify the error of its argument by more than
`1 / √(2 π)`. -/
@[roundoff_rule] theorem ndtr_error {a x result inputError localError : ℝ}
    (hinput : |a - x| ≤ inputError) (hlocal : |result - ndtr a| ≤ localError) :
    |result - ndtr x| ≤ 1 / √(2 * Real.pi) * inputError + localError :=
  compose_error hlocal ((abs_ndtr_sub_ndtr_le a x).trans
    (mul_le_mul_of_nonneg_left hinput (by positivity)))

/-- The normal distribution function turns a mixed error of its argument into the absolute error
`1 / √(2 π) (r |x₀| + a)`. -/
@[roundoff_rule] theorem MixedError.ndtr {x x₀ r a : ℝ} (h : MixedError x x₀ r a) :
    MixedError (Numerics.ndtr x) (Numerics.ndtr x₀) 0
      (1 / √(2 * Real.pi) * (r * |x₀| + a)) :=
  MixedError.of_abs_sub_le ((abs_ndtr_sub_ndtr_le x x₀).trans
    (mul_le_mul_of_nonneg_left h.bound (by positivity)))

end FloatLib.Numerics

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Numerics
open ComparisonRounding (Operand)
open LimitRounding (Rule unary)

variable {fmt : FloatFormat}

/--
The rules of the normal distribution function: `ndtr 0 = 1 / 2`, `ndtr (-∞) = +0`, `ndtr (+∞) = 1`,
and at every other finite operand the enclosures `Enclosure.ndtr` of `ndtr x`, a positive real. From
enclosures the result is the real result rounded once where it is certified, and within the bound of
a limit rounding otherwise.
-/
def ndtrRule : Operand → Rule
  | .finite _ value =>
      if value = 0 then .rational (1 / 2)
      else .limit (Enclosure.ndtr value) ⟨_, Enclosure.converges_ndtr value⟩ (some false)
  | .infinite negative => if negative then .zero false else .rational 1

/--
The normal distribution function with its certificate: the value and a flag. For an IEEE descriptor
and a finite argument, a true flag makes the value `ndtr x` rounded once (`ndtr_eq_roundReal`). The
rules of the special values return `true` too.
-/
def ndtrChecked (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt × Bool :=
  unary ndtrRule x mode

/--
The distribution function `ndtr x` of the standard normal distribution, rounded in the direction
`mode`.

For an IEEE descriptor and a finite argument, a certified result is `Numerics.ndtr x`,
Mathlib's `ProbabilityTheory.cdf (gaussianReal 0 1) x`, rounded once (`ndtr_eq_roundReal`), also
where `ndtr x` is far below the least positive number, and every result is finite and within
`u |ndtr x| + 2 η` of it (`ndtr_finite_rounding`). `ndtr 0 = 1 / 2`,
`ndtr (-∞) = +0`, `ndtr (+∞) = 1`, and a NaN gives that NaN quieted.
-/
def ndtr (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt :=
  (ndtrChecked x mode).1

/--
The flag of `ndtrChecked`: for an IEEE descriptor and a finite argument, `true` makes `ndtr x mode`
`ndtr x` rounded once.
-/
def ndtrCertified (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Bool :=
  (ndtrChecked x mode).2

/-- At every finite operand the rule of the normal distribution function delivers `ndtr` of its
value. -/
theorem ndtrRule_denotes (negative : Bool) (q : ℚ) :
    (ndtrRule (.finite negative q)).Denotes (Numerics.ndtr q) := by
  simp only [ndtrRule]
  split_ifs with hq
  · change Numerics.ndtr (q : ℝ) = ((1 / 2 : ℚ) : ℝ)
    rw [hq, Rat.cast_zero, Numerics.ndtr_zero]
    norm_num
  · exact ⟨Enclosure.converges_ndtr q, AlgebraicRounding.signOf_of_pos (Numerics.ndtr_pos _)⟩

/-- The rule of the normal distribution function at a finite operand stays within one in
magnitude. -/
theorem ndtrRule_bounded (negative : Bool) (q : ℚ) :
    (ndtrRule (.finite negative q)).Bounded 1 := by
  simp only [ndtrRule]
  split_ifs
  · change |(1 / 2 : ℚ)| ≤ 1
    rw [abs_of_pos] <;> norm_num
  · exact fun n => ⟨by linarith [(Enclosure.ndtr_bounds q n).1], (Enclosure.ndtr_bounds q n).2⟩

/--
**A certified `ndtr` is correctly rounded.** For an IEEE descriptor and a finite argument with
the exact value `q`, a certified result is `ndtr q` rounded once in the direction `mode`.
-/
theorem ndtr_eq_roundReal (hfmt : fmt.isIEEE = true) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (mode : IEEERoundingMode := .nearest)
    (hcertified : ndtrCertified x mode = true) :
    ndtr x mode = roundReal fmt mode (Numerics.ndtr q) := by
  have h := LimitRounding.unary_eq_roundReal hfmt hq (ndtrRule_denotes (signBit x) q) mode
    hcertified
  rw [ndtr, ndtrChecked, h]
  exact roundReal_of_ne_zero fmt mode (Numerics.ndtr_pos _).ne' _

/-- A certified `ndtr` of a finite argument meets the contract `RoundsTo` of one rounding of
`ndtr q`, with a clear sign bit: the value is positive. -/
theorem ndtr_roundsTo (hfmt : fmt.isIEEE = true) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (mode : IEEERoundingMode := .nearest)
    (hcertified : ndtrCertified x mode = true) :
    RoundsTo fmt mode (Numerics.ndtr q) false (ndtr x mode) := by
  have hpos := Numerics.ndtr_pos (q : ℝ)
  have h := LimitRounding.unary_roundsTo hfmt hq (ndtrRule_denotes (signBit x) q)
    (Or.inl hpos.ne') mode hcertified
  rwa [decide_eq_false (not_lt.mpr hpos.le)] at h

/--
**Every `ndtr` of a finite argument is finite and accurate.** For an IEEE descriptor, a finite
argument and every direction, the result is finite and within `u |ndtr x| + 2 η` of `ndtr x`,
certified or not.
-/
theorem ndtr_finite_rounding (hfmt : fmt.isIEEE = true) {x : Model fmt}
    (hx : isFinite x = true) (mode : IEEERoundingMode := .nearest) :
    isFinite (ndtr x mode) = true ∧
      MixedError (toReal (ndtr x mode)) (Numerics.ndtr (toReal x)) (unitRoundoffIn fmt mode)
        (2 * underflowErrorIn fmt mode) := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
    (by rw [Algebraic.toRat?_isSome_eq_isFinite, hx] : (toRat? x).isSome)
  rw [Algebraic.toReal_of_toRat?_eq_some hq]
  exact LimitRounding.unary_finite_rounding hfmt mode hq (ndtrRule_denotes (signBit x) q)
    (ndtrRule_bounded (signBit x) q) (by simpa using one_le_toReal_posMaxFinite fmt)

/-- The normal distribution function of a finite argument, to nearest even, is within
`u |ndtr x| + 2 η` of `ndtr x`, with no premise on the range and with or without a
certificate. -/
@[roundoff_rule] theorem ndtr_rounding (x : Model fmt) (hfmt : fmt.isIEEE = true)
    (hx : isFinite x = true) :
    MixedError (toReal (ndtr x)) (Numerics.ndtr (toReal x)) (unitRoundoffAt fmt)
      (2 * underflowErrorAt fmt) := by
  simpa using (ndtr_finite_rounding hfmt hx .nearest).2

/-- The same bound as an absolute error, for the absolute analysis of `roundoff`. -/
@[roundoff_rule] theorem abs_toReal_ndtr_sub_le (x : Model fmt) (hfmt : fmt.isIEEE = true)
    (hx : isFinite x = true) :
    |toReal (ndtr x) - Numerics.ndtr (toReal x)| ≤
      unitRoundoffAt fmt * |Numerics.ndtr (toReal x)| + 2 * underflowErrorAt fmt :=
  (ndtr_rounding x hfmt hx).bound

/-- The normal distribution function of a finite argument is finite. -/
@[roundoff_rule] theorem isFinite_ndtr (x : Model fmt) (hfmt : fmt.isIEEE = true)
    (hx : isFinite x = true) : isFinite (ndtr x) = true :=
  (ndtr_finite_rounding hfmt hx .nearest).1

end Model
end FloatLib.Floats.Formats.BinaryInterchange
