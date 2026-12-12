/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLib.Tactic.Roundoff.Extension -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.Rounding.DirectedRange
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel
public import FloatLib.Floats.Formats.BinaryInterchange.Complex.Elementary.SigmoidProof
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import FloatLib.Tactic.Roundoff.Extension

/-!
# Correctly rounded sigmoid function of a real argument

`Model.sigmoid x mode` is Mathlib's `Real.sigmoid`, the logistic function `1 / (1 + exp (-x))`,
rounded once in the direction `mode`, for every format descriptor: an IEEE format, or one
without an infinity or without a negative zero. It is the real part of the complex sigmoid
function at `x + 0 i`, computed from the exact comparators of `tanh` at `x / 2`, so nothing
overflows before the rounding, and a result of the size of `exp x` keeps its accuracy down to
the underflow threshold.

* `sigmoid_eq_roundReal`: at a finite argument the result is `Model.roundReal` of
  `Real.sigmoid x`, the specification of a correctly rounded operation;
* `sigmoid_roundsTo`: it meets the contract `RoundsTo` of one rounding, with a clear sign bit;
* `sigmoid_finite_roundAt`: it is finite and denotes the grid rounding, since the exact value
  lies between zero and one. `toReal_sigmoid` is that value to nearest even, as a `roundoff`
  rule. The rule writes the function out as `1 / (1 + exp (-x))`, so that `roundoff` propagates
  the error of a computed argument through the exponential.

A NaN gives a quiet NaN, `+∞` gives one and `-∞` gives a positive zero.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

variable {fmt : FloatFormat}

/--
The sigmoid function `Real.sigmoid x = 1 / (1 + exp (-x))`, rounded once in the direction
`mode`.

A NaN gives a quiet NaN, `+∞` gives one and `-∞` gives a positive zero.
-/
def sigmoid (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt :=
  match toRat? x with
  | some q => (ExecComplex.sigmoidRat fmt q 0).re.round mode
  | none =>
      if isNaN x then quietNaN x
      else if signBit x then zero fmt false
      else posOne fmt

/-- The real part of the complex sigmoid function at a real argument is the real sigmoid
function. -/
private theorem sigmoid_re (t : ℝ) :
    ((1 + Complex.exp (-(⟨t, ((0 : ℚ) : ℝ)⟩ : ℂ)))⁻¹).re = Real.sigmoid t := by
  have hreal : (⟨t, ((0 : ℚ) : ℝ)⟩ : ℂ) = (t : ℂ) := by
    apply Complex.ext <;> simp
  have hvalue : (1 + Complex.exp (-(t : ℂ)))⁻¹ = (((1 + Real.exp (-t))⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hreal, hvalue, Complex.ofReal_re, Real.sigmoid_def]

/--
**The sigmoid function is correctly rounded.** At a finite argument with the exact value `q`,
in every rounding direction and for every format descriptor, `sigmoid` is the rounding
`Model.roundReal` of `Real.sigmoid q`.
-/
theorem sigmoid_eq_roundReal {x : Model fmt} {q : ℚ} (hq : toRat? x = some q)
    (mode : IEEERoundingMode := .nearest) :
    sigmoid x mode = roundReal fmt mode (Real.sigmoid q) := by
  have h := (ExecComplex.sigmoidRat_denotes (fmt := fmt) q 0).1.round mode
  simp only at h
  rw [sigmoid_re] at h
  simp only [sigmoid, hq]
  exact h

/-- At a finite argument `sigmoid` meets the contract of one rounding of `Real.sigmoid q`, with
a clear sign bit: the value is positive. -/
theorem sigmoid_roundsTo {x : Model fmt} {q : ℚ} (hq : toRat? x = some q)
    (mode : IEEERoundingMode := .nearest) :
    RoundsTo fmt mode (Real.sigmoid q) false (sigmoid x mode) := by
  have hpos : (0 : ℝ) < Real.sigmoid q := Real.sigmoid_pos _
  have h := roundReal_roundsTo (fmt := fmt) mode hpos.ne' false
  rwa [decide_eq_false (not_lt.mpr hpos.le), ← sigmoid_eq_roundReal hq mode] at h

/-- At a finite argument `sigmoid` is finite and denotes the grid rounding of
`Real.sigmoid x`, in every direction and for every format descriptor: the exact value lies
between zero and one. -/
theorem sigmoid_finite_roundAt {x : Model fmt} (hx : isFinite x = true)
    (mode : IEEERoundingMode := .nearest) :
    isFinite (sigmoid x mode) = true ∧
      toReal (sigmoid x mode) = roundAt fmt (Real.sigmoid (toReal x)) mode := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
    (by rw [Algebraic.toRat?_isSome_eq_isFinite, hx] : (toRat? x).isSome)
  have hrange : |Real.sigmoid (q : ℝ)| ≤ toReal (posMaxFinite fmt) := by
    rw [abs_of_pos (Real.sigmoid_pos _)]
    exact (Real.sigmoid_lt_one _).le.trans (one_le_toReal_posMaxFinite fmt)
  rw [sigmoid_eq_roundReal hq mode, Algebraic.toReal_of_toRat?_eq_some hq]
  exact roundReal_finite_roundAt mode hrange false

/-- The sigmoid function of a finite argument is `1 / (1 + exp (-x))` rounded once to nearest
even, with no premise on the range. The reference is `Real.sigmoid` written out. -/
@[roundoff_rule] theorem toReal_sigmoid (x : Model fmt) (hx : isFinite x = true) :
    toReal (sigmoid x) = roundAt fmt (1 / (1 + Real.exp (-toReal x))) := by
  rw [(sigmoid_finite_roundAt hx).2, Real.sigmoid_def, one_div]

/-- The sigmoid function of a finite argument is finite. -/
@[roundoff_rule] theorem isFinite_sigmoid (x : Model fmt) (hx : isFinite x = true) :
    isFinite (sigmoid x) = true :=
  (sigmoid_finite_roundAt hx).1

end Model
end FloatLib.Floats.Formats.BinaryInterchange
