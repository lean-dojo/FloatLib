/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.IncompleteGamma
public import FloatLib.Numerics.Enclosure.Special.IncompleteGammaGrad

/-!
# The derivative of the incomplete gamma function in its first argument

`Model.igammaGradA a x mode` is `Numerics.igammaGradA a x = ∂P (a, x) / ∂a`, Mathlib's `deriv`
of the regularized lower incomplete gamma function in its first argument, for every binary
`FloatFormat` and every rounding direction. It is a function of two operands of
`LimitRounding`: the real result is known by the convergent enclosures
`Enclosure.igammaGradA`, and it is rounded once when an enclosure decides the rounding.

For an IEEE descriptor, a finite `a > 0` and a finite `x ≥ 0`:

* `igammaGradA_eq_roundReal`: a certified result (`igammaGradACertified`) is the real result
  rounded once in the direction `mode`. `igammaGradA_roundsTo` states it as the contract
  `RoundsTo`.
* `igammaGradA_finite_rounding`: where the real result is at least half of `limitTolerance fmt`
  below the largest finite number in magnitude, the result is finite and within `u |v| + 2 η`
  of it, in every direction, certified or not.
* `igammaGradA_rounding`, `abs_toReal_igammaGradA_sub_le`: the bound of a finite result to
  nearest even, in the mixed and the absolute form.

`roundoff` has no rule for the real function: a rule carries the error of a computed argument
through the function, and no bound on that is proved here. It reads a call from
`igammaGradA_rounding` given as a hypothesis, and bounds the result against the function at the
arguments of the call.

Special values: `+0` at `x = 0` and at `x = +∞`, where `P` does not depend on `a`. The result is
the default NaN at `a ≤ 0`, at `x < 0`, and at an infinite `a`, and a NaN operand gives that NaN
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
The rules of `∂P / ∂a`: at finite `a > 0`, `+0` at `x = 0` and at `x = +∞`, and the enclosures
`Enclosure.igammaGradA` of `∂P (a, x) / ∂a` at a finite `x > 0`. Every other pair is invalid. From
enclosures the result is the real result rounded once where it is certified, and within the bound of
a limit rounding otherwise.
-/
def igammaGradARule : Operand → Operand → Rule
  | .finite _ a, .finite _ x =>
      if ha : 0 < a then
        if hx : 0 < x then
          .limit (Enclosure.igammaGradA a x ha) ⟨_, Enclosure.converges_igammaGradA ha hx⟩ none
        else if x = 0 then .zero false
        else .invalid
      else .invalid
  | .finite _ a, .infinite negative => if 0 < a ∧ negative = false then .zero false else .invalid
  | .infinite _, _ => .invalid

/--
`∂P / ∂a` with its certificate: the value and a flag. For an IEEE descriptor and finite arguments
`a > 0` and `x ≥ 0`, a true flag makes the value `∂P / ∂a` rounded once
(`igammaGradA_eq_roundReal`). The rules of the special values return `true` too.
-/
def igammaGradAChecked (a x : Model fmt) (mode : IEEERoundingMode := .nearest) :
    Model fmt × Bool :=
  binary igammaGradARule a x mode

/--
The derivative `∂P (a, x) / ∂a` of the regularized lower incomplete gamma function in its first
argument, rounded in the direction `mode`.

It is the derivative of `P` itself. The derivative of a gamma sample in its shape parameter,
`-(∂P / ∂a) / (∂P / ∂x)`, is `Model.randomGammaGrad`.

For an IEEE descriptor, a finite `a > 0` and a finite `x ≥ 0`, a certified result is
`Numerics.igammaGradA a x`, Mathlib's `deriv` of `fun s => igamma s x` at `a`, rounded once
(`igammaGradA_eq_roundReal`), and a finite result to nearest is within `u |v| + 2 η` of it
(`igammaGradA_rounding`).
-/
def igammaGradA (a x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt :=
  (igammaGradAChecked a x mode).1

/--
The flag of `igammaGradAChecked`: for an IEEE descriptor and finite arguments `a > 0` and `x ≥ 0`,
`true` makes `igammaGradA a x mode` `∂P / ∂a` rounded once.
-/
def igammaGradACertified (a x : Model fmt) (mode : IEEERoundingMode := .nearest) : Bool :=
  (igammaGradAChecked a x mode).2

/-- At finite operands `a > 0` and `x ≥ 0` the rule delivers `Numerics.igammaGradA a x`. -/
theorem igammaGradARule_denotes (sa sx : Bool) {a x : ℚ} (ha : 0 < a) (hx : 0 ≤ x) :
    (igammaGradARule (.finite sa a) (.finite sx x)).Denotes (Numerics.igammaGradA a x) := by
  simp only [igammaGradARule, ha, ↓reduceDIte]
  split_ifs with hpos hzero
  · exact ⟨Enclosure.converges_igammaGradA ha hpos, AlgebraicRounding.signOf_none _⟩
  · change Numerics.igammaGradA (a : ℝ) (x : ℝ) = 0
    rw [hzero, Rat.cast_zero, Numerics.igammaGradA_zero]
  · exact absurd (lt_of_le_of_ne hx (Ne.symm hzero)) hpos

/-- The rule at finite operands `a > 0` and `x ≥ 0` delivers a positive zero for an exact
zero. -/
theorem zeroSign_igammaGradARule (sa sx : Bool) {a x : ℚ} (ha : 0 < a) (hx : 0 ≤ x) :
    (igammaGradARule (.finite sa a) (.finite sx x)).zeroSign = false := by
  simp only [igammaGradARule, ha, ↓reduceDIte]
  split_ifs with hpos hzero
  · rfl
  · rfl
  · exact absurd (lt_of_le_of_ne hx (Ne.symm hzero)) hpos

/--
**A certified `igammaGradA` is correctly rounded.** For an IEEE descriptor and finite arguments
with the exact values `p > 0` and `q ≥ 0`, a certified result is `∂P (p, q) / ∂a` rounded once
in the direction `mode`.
-/
theorem igammaGradA_eq_roundReal (hfmt : fmt.isIEEE = true) {a x : Model fmt} {p q : ℚ}
    (ha : toRat? a = some p) (hx : toRat? x = some q) (hp : 0 < p) (hq : 0 ≤ q)
    (mode : IEEERoundingMode := .nearest) (hcertified : igammaGradACertified a x mode = true) :
    igammaGradA a x mode = roundReal fmt mode (Numerics.igammaGradA p q) := by
  have h := LimitRounding.binary_eq_roundReal hfmt ha hx
    (igammaGradARule_denotes (signBit a) (signBit x) hp hq) mode hcertified
  rw [igammaGradA, igammaGradAChecked, h, zeroSign_igammaGradARule _ _ hp hq]

/-- A certified `igammaGradA` of finite arguments `a > 0` and `x ≥ 0` meets the contract
`RoundsTo` of one rounding of `∂P (p, q) / ∂a`, with a clear sign bit on a zero. -/
theorem igammaGradA_roundsTo (hfmt : fmt.isIEEE = true) {a x : Model fmt} {p q : ℚ}
    (ha : toRat? a = some p) (hx : toRat? x = some q) (hp : 0 < p) (hq : 0 ≤ q)
    (mode : IEEERoundingMode := .nearest) (hcertified : igammaGradACertified a x mode = true) :
    RoundsTo fmt mode (Numerics.igammaGradA p q) (decide (Numerics.igammaGradA p q < 0))
      (igammaGradA a x mode) :=
  LimitRounding.binary_roundsTo hfmt ha hx
    (igammaGradARule_denotes (signBit a) (signBit x) hp hq)
    (Or.inr (zeroSign_igammaGradARule _ _ hp hq)) mode hcertified

/--
**Every `igammaGradA` within the range is finite and accurate.** For an IEEE descriptor, finite
arguments `a > 0` and `x ≥ 0` and every direction: where `∂P / ∂a` is at least half of
`limitTolerance fmt` below the largest finite number in magnitude, the result is finite and
within `u |v| + 2 η` of it, certified or not.
-/
theorem igammaGradA_finite_rounding (hfmt : fmt.isIEEE = true) {a x : Model fmt}
    (ha : isFinite a = true) (hx : isFinite x = true) (hpos : 0 < toReal a)
    (hnonneg : 0 ≤ toReal x)
    (hrange : |Numerics.igammaGradA (toReal a) (toReal x)| +
      (AlgebraicRounding.limitTolerance fmt : ℝ) / 2 ≤ toReal (posMaxFinite fmt))
    (mode : IEEERoundingMode := .nearest) :
    isFinite (igammaGradA a x mode) = true ∧
      MixedError (toReal (igammaGradA a x mode)) (Numerics.igammaGradA (toReal a) (toReal x))
        (unitRoundoffIn fmt mode) (2 * underflowErrorIn fmt mode) :=
  LimitRounding.binary_toReal_finite_rounding_of_abs_le (F := Numerics.igammaGradA) hfmt mode
    ha hx
    (fun _ _ hp hq => igammaGradARule_denotes _ _ (pos_and_nonneg_of_toReal hp hq hpos hnonneg).1
      (pos_and_nonneg_of_toReal hp hq hpos hnonneg).2) hrange

/-- A finite `igammaGradA` of finite arguments `a > 0` and `x ≥ 0`, to nearest even, is within
`u |v| + 2 η` of `v = ∂P / ∂a`, with or without a certificate. -/
theorem igammaGradA_rounding (a x : Model fmt) (hfmt : fmt.isIEEE = true)
    (ha : isFinite a = true) (hx : isFinite x = true) (hpos : 0 < toReal a)
    (hnonneg : 0 ≤ toReal x) (hout : isFinite (igammaGradA a x) = true) :
    MixedError (toReal (igammaGradA a x)) (Numerics.igammaGradA (toReal a) (toReal x))
      (unitRoundoffAt fmt) (2 * underflowErrorAt fmt) :=
  LimitRounding.binary_toReal_rounding (F := Numerics.igammaGradA) hfmt ha hx
    (fun _ _ hp hq => igammaGradARule_denotes _ _ (pos_and_nonneg_of_toReal hp hq hpos hnonneg).1
      (pos_and_nonneg_of_toReal hp hq hpos hnonneg).2) hout

/-- The same bound as an absolute error. -/
theorem abs_toReal_igammaGradA_sub_le (a x : Model fmt) (hfmt : fmt.isIEEE = true)
    (ha : isFinite a = true) (hx : isFinite x = true) (hpos : 0 < toReal a)
    (hnonneg : 0 ≤ toReal x) (hout : isFinite (igammaGradA a x) = true) :
    |toReal (igammaGradA a x) - Numerics.igammaGradA (toReal a) (toReal x)| ≤
      unitRoundoffAt fmt * |Numerics.igammaGradA (toReal a) (toReal x)| +
        2 * underflowErrorAt fmt :=
  (igammaGradA_rounding a x hfmt ha hx hpos hnonneg hout).bound

end Model
end FloatLib.Floats.Formats.BinaryInterchange
