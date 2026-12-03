/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.IncompleteGamma
public import FloatLib.Numerics.Enclosure.Special.RandomGammaGrad

/-!
# The derivative of a gamma sample in its shape parameter

`Model.randomGammaGrad a x mode` is `Numerics.randomGammaGrad a x = -(∂P / ∂a) / (∂P / ∂x)` for
the regularized lower incomplete gamma function `P (a, x)`, with Mathlib's `deriv` for both
derivatives: the derivative in the shape `a` of a gamma sample `x` at a fixed value of the
distribution function. It is defined for every binary `FloatFormat` and every rounding
direction, as a function of two operands of `LimitRounding` whose real result is known by the
convergent enclosures `Enclosure.randomGammaGrad`.

For an IEEE descriptor, a finite `a > 0` and a finite `x ≥ 0`:

* `randomGammaGrad_eq_roundReal`: a certified result (`randomGammaGradCertified`) is the real
  result rounded once in the direction `mode`. `randomGammaGrad_roundsTo` states it as the
  contract `RoundsTo`.
* `randomGammaGrad_finite_rounding`: where the real result is at least half of
  `limitTolerance fmt` below the largest finite number in magnitude, the result is finite and
  within `u |v| + 2 η` of it, in every direction, certified or not.
* `randomGammaGrad_rounding`, `abs_toReal_randomGammaGrad_sub_le`: the bound of a finite result
  to nearest even, in the mixed and the absolute form.

`roundoff` has no rule for the real function: a rule carries the error of a computed argument
through the function, and no bound on that is proved here. It reads a call from
`randomGammaGrad_rounding` given as a hypothesis, and bounds the result against the function at the
arguments of the call.

Special values: `+0` at `x = 0` and `+∞` at `x = +∞`, the limits there. The result is the
default NaN at `a ≤ 0`, at `x < 0`, and at an infinite `a`, and a NaN operand gives that NaN
quieted.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Numerics
open ComparisonRounding (Operand)
open LimitRounding (Rule binary)

variable {fmt : FloatFormat}

/--
The rules of the derivative of a gamma sample in its shape parameter: at finite `a > 0`, `+0` at
`x = 0`, `+∞` at `x = +∞`, and the enclosures `Enclosure.randomGammaGrad` of the real result at a
finite `x > 0`. Every other pair is invalid. From enclosures the result is the real result rounded
once where it is certified, and within the bound of a limit rounding otherwise.
-/
def randomGammaGradRule : Operand → Operand → Rule
  | .finite _ a, .finite _ x =>
      if ha : 0 < a then
        if hx : 0 < x then
          .limit (Enclosure.randomGammaGrad a x ha)
            ⟨_, Enclosure.converges_randomGammaGrad ha hx⟩ none
        else if x = 0 then .zero false
        else .invalid
      else .invalid
  | .finite _ a, .infinite negative =>
      if 0 < a ∧ negative = false then .infinity false else .invalid
  | .infinite _, _ => .invalid

/--
The derivative of a gamma sample with its certificate: the value and a flag. For an IEEE descriptor
and finite arguments `a > 0` and `x ≥ 0`, a true flag makes the value the real result rounded once
(`randomGammaGrad_eq_roundReal`). The rules of the special values return `true` too.
-/
def randomGammaGradChecked (a x : Model fmt) (mode : IEEERoundingMode := .nearest) :
    Model fmt × Bool :=
  binary randomGammaGradRule a x mode

/--
The derivative `-(∂P / ∂a) / (∂P / ∂x)` of a gamma sample `x` in its shape parameter `a`,
rounded in the direction `mode`.

For an IEEE descriptor, a finite `a > 0` and a finite `x ≥ 0`, a certified result is
`Numerics.randomGammaGrad a x` rounded once (`randomGammaGrad_eq_roundReal`), and a finite
result to nearest is within `u |v| + 2 η` of it (`randomGammaGrad_rounding`).
-/
def randomGammaGrad (a x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt :=
  (randomGammaGradChecked a x mode).1

/--
The flag of `randomGammaGradChecked`: for an IEEE descriptor and finite arguments `a > 0` and
`x ≥ 0`, `true` makes `randomGammaGrad a x mode` the real result rounded once.
-/
def randomGammaGradCertified (a x : Model fmt) (mode : IEEERoundingMode := .nearest) : Bool :=
  (randomGammaGradChecked a x mode).2

/-- At finite operands `a > 0` and `x ≥ 0` the rule delivers `Numerics.randomGammaGrad a x`. -/
theorem randomGammaGradRule_denotes (sa sx : Bool) {a x : ℚ} (ha : 0 < a) (hx : 0 ≤ x) :
    (randomGammaGradRule (.finite sa a) (.finite sx x)).Denotes
      (Numerics.randomGammaGrad a x) := by
  simp only [randomGammaGradRule, ha, ↓reduceDIte]
  split_ifs with hpos hzero
  · exact ⟨Enclosure.converges_randomGammaGrad ha hpos, AlgebraicRounding.signOf_none _⟩
  · change Numerics.randomGammaGrad (a : ℝ) (x : ℝ) = 0
    rw [hzero, Rat.cast_zero, Numerics.randomGammaGrad_zero]
  · exact absurd (lt_of_le_of_ne hx (Ne.symm hzero)) hpos

/-- The rule at finite operands `a > 0` and `x ≥ 0` delivers a positive zero for an exact
zero. -/
theorem zeroSign_randomGammaGradRule (sa sx : Bool) {a x : ℚ} (ha : 0 < a) (hx : 0 ≤ x) :
    (randomGammaGradRule (.finite sa a) (.finite sx x)).zeroSign = false := by
  simp only [randomGammaGradRule, ha, ↓reduceDIte]
  split_ifs with hpos hzero
  · rfl
  · rfl
  · exact absurd (lt_of_le_of_ne hx (Ne.symm hzero)) hpos

/--
**A certified `randomGammaGrad` is correctly rounded.** For an IEEE descriptor and finite
arguments with the exact values `p > 0` and `q ≥ 0`, a certified result is
`Numerics.randomGammaGrad p q` rounded once in the direction `mode`.
-/
theorem randomGammaGrad_eq_roundReal (hfmt : fmt.isIEEE = true) {a x : Model fmt} {p q : ℚ}
    (ha : toRat? a = some p) (hx : toRat? x = some q) (hp : 0 < p) (hq : 0 ≤ q)
    (mode : IEEERoundingMode := .nearest)
    (hcertified : randomGammaGradCertified a x mode = true) :
    randomGammaGrad a x mode = roundReal fmt mode (Numerics.randomGammaGrad p q) := by
  have h := LimitRounding.binary_eq_roundReal hfmt ha hx
    (randomGammaGradRule_denotes (signBit a) (signBit x) hp hq) mode hcertified
  rw [randomGammaGrad, randomGammaGradChecked, h, zeroSign_randomGammaGradRule _ _ hp hq]

/-- For an IEEE descriptor, a certified `randomGammaGrad` of finite arguments `a > 0` and
`x ≥ 0` meets the contract `RoundsTo` of one rounding of the real result, with a clear sign bit
on a zero. -/
theorem randomGammaGrad_roundsTo (hfmt : fmt.isIEEE = true) {a x : Model fmt} {p q : ℚ}
    (ha : toRat? a = some p) (hx : toRat? x = some q) (hp : 0 < p) (hq : 0 ≤ q)
    (mode : IEEERoundingMode := .nearest)
    (hcertified : randomGammaGradCertified a x mode = true) :
    RoundsTo fmt mode (Numerics.randomGammaGrad p q)
      (decide (Numerics.randomGammaGrad p q < 0)) (randomGammaGrad a x mode) :=
  LimitRounding.binary_roundsTo hfmt ha hx
    (randomGammaGradRule_denotes (signBit a) (signBit x) hp hq)
    (Or.inr (zeroSign_randomGammaGradRule _ _ hp hq)) mode hcertified

/--
**Every `randomGammaGrad` within the range is finite and accurate.** For an IEEE descriptor,
finite arguments `a > 0` and `x ≥ 0` and every direction: where the real result is at least
half of `limitTolerance fmt` below the largest finite number in magnitude, the result is finite
and within `u |v| + 2 η` of it, certified or not.
-/
theorem randomGammaGrad_finite_rounding (hfmt : fmt.isIEEE = true) {a x : Model fmt}
    (ha : isFinite a = true) (hx : isFinite x = true) (hpos : 0 < toReal a)
    (hnonneg : 0 ≤ toReal x)
    (hrange : |Numerics.randomGammaGrad (toReal a) (toReal x)| +
      (AlgebraicRounding.limitTolerance fmt : ℝ) / 2 ≤ toReal (posMaxFinite fmt))
    (mode : IEEERoundingMode := .nearest) :
    isFinite (randomGammaGrad a x mode) = true ∧
      MixedError (toReal (randomGammaGrad a x mode))
        (Numerics.randomGammaGrad (toReal a) (toReal x)) (unitRoundoffIn fmt mode)
        (2 * underflowErrorIn fmt mode) :=
  LimitRounding.binary_toReal_finite_rounding_of_abs_le (F := Numerics.randomGammaGrad) hfmt
    mode ha hx
    (fun _ _ hp hq => randomGammaGradRule_denotes _ _
      (pos_and_nonneg_of_toReal hp hq hpos hnonneg).1
      (pos_and_nonneg_of_toReal hp hq hpos hnonneg).2) hrange

/-- For an IEEE descriptor, a finite `randomGammaGrad` of finite arguments `a > 0` and `x ≥ 0`,
to nearest even, is within `u |v| + 2 η` of the real result `v`, with or without a
certificate. -/
theorem randomGammaGrad_rounding (a x : Model fmt) (hfmt : fmt.isIEEE = true)
    (ha : isFinite a = true) (hx : isFinite x = true) (hpos : 0 < toReal a)
    (hnonneg : 0 ≤ toReal x) (hout : isFinite (randomGammaGrad a x) = true) :
    MixedError (toReal (randomGammaGrad a x)) (Numerics.randomGammaGrad (toReal a) (toReal x))
      (unitRoundoffAt fmt) (2 * underflowErrorAt fmt) :=
  LimitRounding.binary_toReal_rounding (F := Numerics.randomGammaGrad) hfmt ha hx
    (fun _ _ hp hq => randomGammaGradRule_denotes _ _
      (pos_and_nonneg_of_toReal hp hq hpos hnonneg).1
      (pos_and_nonneg_of_toReal hp hq hpos hnonneg).2) hout

/-- The same bound as an absolute error. -/
theorem abs_toReal_randomGammaGrad_sub_le (a x : Model fmt) (hfmt : fmt.isIEEE = true)
    (ha : isFinite a = true) (hx : isFinite x = true) (hpos : 0 < toReal a)
    (hnonneg : 0 ≤ toReal x) (hout : isFinite (randomGammaGrad a x) = true) :
    |toReal (randomGammaGrad a x) - Numerics.randomGammaGrad (toReal a) (toReal x)| ≤
      unitRoundoffAt fmt * |Numerics.randomGammaGrad (toReal a) (toReal x)| +
        2 * underflowErrorAt fmt :=
  (randomGammaGrad_rounding a x hfmt ha hx hpos hnonneg hout).bound

end Model
end FloatLib.Floats.Formats.BinaryInterchange
