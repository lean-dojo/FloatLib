/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLib.Tactic.Roundoff.Extension -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Limit.Proof
public import FloatLib.Numerics.Enclosure.Special.IncompleteGamma
public import FloatLib.Numerics.ErrorBound.Algebra
public import FloatLib.Numerics.MixedError.Basic
public import FloatLib.Tactic.Roundoff.Extension

/-!
# The regularized incomplete gamma functions

`Model.igamma a x mode` and `Model.igammac a x mode` are the regularized incomplete gamma
functions `Numerics.igamma a x = P (a, x)` and `Numerics.igammac a x = Q (a, x) = 1 - P (a, x)`,
defined with Mathlib's `Real.Gamma`, for every binary `FloatFormat` and every rounding
direction. They are functions of two operands of `LimitRounding`: the real result is known by
the convergent enclosures `Enclosure.igamma` and `Enclosure.igammac`, and it is rounded once
when an enclosure decides the rounding.

For an IEEE descriptor, a finite `a > 0` and a finite `x ≥ 0`:

* `igamma_eq_roundReal`, `igammac_eq_roundReal`: a certified result (`igammaCertified`,
  `igammacCertified`) is the real result rounded once in the direction `mode`. `igamma_roundsTo`
  and `igammac_roundsTo` state it as the contract `RoundsTo`.
* `igamma_finite_rounding`, `igammac_finite_rounding`: every result, certified or not, is finite
  and within `u |v| + 2 η` of the real result `v`, in every direction.
* `igamma_rounding`, `abs_toReal_igamma_sub_le`, `isFinite_igamma` and the same three for
  `igammac`: those bounds to nearest even, in the mixed and the absolute form.

The six are rules of `roundoff`, and `Numerics.igamma_error`, `MixedError.igamma` and the same
two for `igammac` carry the errors of positive arguments through the real functions: that of
`a` times `igammaShapeSlope`, and that of `x` times `max (x ^ (a₀ - 1)) (x₀ ^ (a₀ - 1)) / Γ a₀`.

Special values: `P (a, 0) = +0` and `Q (a, 0) = 1`, `P (a, +∞) = 1` and `Q (a, +∞) = +0`,
`P (+∞, x) = +0` and `Q (+∞, x) = 1` at a finite `x ≥ 0`. The result is the default NaN at
`a ≤ 0`, at `x < 0`, at `a = -∞`, at `x = -∞` and at `a = x = +∞`, and a NaN operand gives that
NaN quieted.
-/

@[expose] public section

namespace FloatLib.Numerics

/-- For positive `a`, `a₀`, `x` and `x₀`, `P (a, x)` passes on the error of its first argument
times `igammaShapeSlope` and that of its second argument times
`max (x ^ (a₀ - 1)) (x₀ ^ (a₀ - 1)) / Γ a₀`, plus the local error of the result. -/
@[roundoff_rule] theorem igamma_error
    {a x a₀ x₀ result firstError secondError localError : ℝ} (ha : 0 < a) (ha₀ : 0 < a₀)
    (hx : 0 < x) (hx₀ : 0 < x₀) (hfirst : |a - a₀| ≤ firstError)
    (hsecond : |x - x₀| ≤ secondError) (hlocal : |result - igamma a x| ≤ localError) :
    |result - igamma a₀ x₀| ≤ igammaShapeSlope a a₀ * firstError +
      max (x ^ (a₀ - 1)) (x₀ ^ (a₀ - 1)) / Real.Gamma a₀ * secondError + localError :=
  compose_error hlocal ((abs_igamma_sub_igamma_le ha ha₀ hx hx₀).trans (add_le_add
    (mul_le_mul_of_nonneg_left hfirst (igammaShapeSlope_nonneg ha ha₀))
    (mul_le_mul_of_nonneg_left hsecond (div_nonneg (le_max_of_le_left
      (Real.rpow_nonneg hx.le _)) (Real.Gamma_pos_of_pos ha₀).le))))

/-- For positive `a`, `a₀`, `x` and `x₀`, `P (a, x)` turns mixed errors of its arguments into
the absolute error `igammaShapeSlope a a₀ (ra |a₀| + ea) +
  max (x ^ (a₀ - 1)) (x₀ ^ (a₀ - 1)) / Γ a₀ (rx |x₀| + ex)`. -/
@[roundoff_rule] theorem MixedError.igamma {a a₀ ra ea x x₀ rx ex : ℝ}
    (ha : MixedError a a₀ ra ea) (hx : MixedError x x₀ rx ex) (hapos : 0 < a) (hapos₀ : 0 < a₀)
    (hxpos : 0 < x) (hxpos₀ : 0 < x₀) :
    MixedError (Numerics.igamma a x) (Numerics.igamma a₀ x₀) 0
      (igammaShapeSlope a a₀ * (ra * |a₀| + ea) +
        max (x ^ (a₀ - 1)) (x₀ ^ (a₀ - 1)) / Real.Gamma a₀ * (rx * |x₀| + ex)) :=
  MixedError.of_abs_sub_le ((abs_igamma_sub_igamma_le hapos hapos₀ hxpos hxpos₀).trans
    (add_le_add (mul_le_mul_of_nonneg_left ha.bound (igammaShapeSlope_nonneg hapos hapos₀))
      (mul_le_mul_of_nonneg_left hx.bound (div_nonneg (le_max_of_le_left
        (Real.rpow_nonneg hxpos.le _)) (Real.Gamma_pos_of_pos hapos₀).le))))

/-- For positive `a`, `a₀`, `x` and `x₀`, `Q (a, x)` passes on the errors of its arguments as
`P (a, x)` does (`igamma_error`), plus the local error of the result. -/
@[roundoff_rule] theorem igammac_error
    {a x a₀ x₀ result firstError secondError localError : ℝ} (ha : 0 < a) (ha₀ : 0 < a₀)
    (hx : 0 < x) (hx₀ : 0 < x₀) (hfirst : |a - a₀| ≤ firstError)
    (hsecond : |x - x₀| ≤ secondError) (hlocal : |result - igammac a x| ≤ localError) :
    |result - igammac a₀ x₀| ≤ igammaShapeSlope a a₀ * firstError +
      max (x ^ (a₀ - 1)) (x₀ ^ (a₀ - 1)) / Real.Gamma a₀ * secondError + localError :=
  compose_error hlocal ((abs_igammac_sub_igammac_le ha ha₀ hx hx₀).trans (add_le_add
    (mul_le_mul_of_nonneg_left hfirst (igammaShapeSlope_nonneg ha ha₀))
    (mul_le_mul_of_nonneg_left hsecond (div_nonneg (le_max_of_le_left
      (Real.rpow_nonneg hx.le _)) (Real.Gamma_pos_of_pos ha₀).le))))

/-- For positive `a`, `a₀`, `x` and `x₀`, `Q (a, x)` turns mixed errors of its arguments into
the absolute error of `P (a, x)` (`MixedError.igamma`). -/
@[roundoff_rule] theorem MixedError.igammac {a a₀ ra ea x x₀ rx ex : ℝ}
    (ha : MixedError a a₀ ra ea) (hx : MixedError x x₀ rx ex) (hapos : 0 < a) (hapos₀ : 0 < a₀)
    (hxpos : 0 < x) (hxpos₀ : 0 < x₀) :
    MixedError (Numerics.igammac a x) (Numerics.igammac a₀ x₀) 0
      (igammaShapeSlope a a₀ * (ra * |a₀| + ea) +
        max (x ^ (a₀ - 1)) (x₀ ^ (a₀ - 1)) / Real.Gamma a₀ * (rx * |x₀| + ex)) :=
  MixedError.of_abs_sub_le ((abs_igammac_sub_igammac_le hapos hapos₀ hxpos hxpos₀).trans
    (add_le_add (mul_le_mul_of_nonneg_left ha.bound (igammaShapeSlope_nonneg hapos hapos₀))
      (mul_le_mul_of_nonneg_left hx.bound (div_nonneg (le_max_of_le_left
        (Real.rpow_nonneg hxpos.le _)) (Real.Gamma_pos_of_pos hapos₀).le))))

end FloatLib.Numerics

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Numerics
open ComparisonRounding (Operand)
open LimitRounding (Rule binary)

variable {fmt : FloatFormat}

/-! ## The lower function -/

/--
The rules of `P (a, x)`: at finite `a > 0`, `+0` at `x = 0` and the enclosures `Enclosure.igamma` of
`P (a, x)` at `x > 0`. `P (a, +∞) = 1` and `P (+∞, x) = +0` for finite `a > 0` and `x ≥ 0`. Every
other pair is invalid. From enclosures the result is the real result rounded once where it is
certified, and within the bound of a limit rounding otherwise.
-/
def igammaRule : Operand → Operand → Rule
  | .finite _ a, .finite _ x =>
      if ha : 0 < a then
        if hx : 0 < x then
          .limit (Enclosure.igamma a x ha) ⟨_, Enclosure.converges_igamma ha hx⟩ (some false)
        else if x = 0 then .zero false
        else .invalid
      else .invalid
  | .finite _ a, .infinite negative => if 0 < a ∧ negative = false then .rational 1 else .invalid
  | .infinite negative, .finite _ x => if negative = false ∧ 0 ≤ x then .zero false else .invalid
  | .infinite _, .infinite _ => .invalid

/--
`P (a, x)` with its certificate: the value and a flag. For an IEEE descriptor and finite arguments
`a > 0` and `x ≥ 0`, a true flag makes the value `P (a, x)` rounded once (`igamma_eq_roundReal`).
The rules of the special values return `true` too.
-/
def igammaChecked (a x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt × Bool :=
  binary igammaRule a x mode

/--
The regularized lower incomplete gamma function `P (a, x)`, rounded in the direction `mode`.

For an IEEE descriptor, a finite `a > 0` and a finite `x ≥ 0`, a certified result is
`Numerics.igamma a x = (∫₀ˣ t ^ (a - 1) exp (-t) dt) / Γ a` rounded once (`igamma_eq_roundReal`),
and every result is finite and within `u |v| + 2 η` of it (`igamma_finite_rounding`).
-/
def igamma (a x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt :=
  (igammaChecked a x mode).1

/--
The flag of `igammaChecked`: for an IEEE descriptor and finite arguments `a > 0` and `x ≥ 0`, `true`
makes `igamma a x mode` `P (a, x)` rounded once.
-/
def igammaCertified (a x : Model fmt) (mode : IEEERoundingMode := .nearest) : Bool :=
  (igammaChecked a x mode).2

/-- At finite operands `a > 0` and `x ≥ 0` the rule of `P` delivers `Numerics.igamma a x`. -/
theorem igammaRule_denotes (sa sx : Bool) {a x : ℚ} (ha : 0 < a) (hx : 0 ≤ x) :
    (igammaRule (.finite sa a) (.finite sx x)).Denotes (Numerics.igamma a x) := by
  have hreal : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  simp only [igammaRule, ha, ↓reduceDIte]
  split_ifs with hpos hzero
  · have hxreal : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hpos
    exact ⟨Enclosure.converges_igamma ha hpos,
      AlgebraicRounding.signOf_of_pos (Numerics.igamma_pos hreal hxreal)⟩
  · change Numerics.igamma (a : ℝ) (x : ℝ) = 0
    rw [hzero, Rat.cast_zero, Numerics.igamma_zero]
  · exact absurd (lt_of_le_of_ne hx (Ne.symm hzero)) hpos

/-- The rule of `P` at finite operands `a > 0` and `x ≥ 0` stays within one in magnitude. -/
theorem igammaRule_bounded (sa sx : Bool) {a x : ℚ} (ha : 0 < a) (hx : 0 ≤ x) :
    (igammaRule (.finite sa a) (.finite sx x)).Bounded 1 := by
  simp only [igammaRule, ha, ↓reduceDIte]
  split_ifs with hpos hzero
  · exact fun n =>
      ⟨by linarith [(Enclosure.igamma_bounds a x ha n).1], (Enclosure.igamma_bounds a x ha n).2⟩
  · trivial
  · exact absurd (lt_of_le_of_ne hx (Ne.symm hzero)) hpos

/-- The rule of `P` at finite operands `a > 0` and `x ≥ 0` delivers a positive zero for an exact
zero. -/
theorem zeroSign_igammaRule (sa sx : Bool) {a x : ℚ} (ha : 0 < a) (hx : 0 ≤ x) :
    (igammaRule (.finite sa a) (.finite sx x)).zeroSign = false := by
  simp only [igammaRule, ha, ↓reduceDIte]
  split_ifs with hpos hzero
  · rfl
  · rfl
  · exact absurd (lt_of_le_of_ne hx (Ne.symm hzero)) hpos

/--
**A certified `igamma` is correctly rounded.** For an IEEE descriptor and finite arguments with
the exact values `p > 0` and `q ≥ 0`, a certified result is `P (p, q)` rounded once in the
direction `mode`.
-/
theorem igamma_eq_roundReal (hfmt : fmt.isIEEE = true) {a x : Model fmt} {p q : ℚ}
    (ha : toRat? a = some p) (hx : toRat? x = some q) (hp : 0 < p) (hq : 0 ≤ q)
    (mode : IEEERoundingMode := .nearest) (hcertified : igammaCertified a x mode = true) :
    igamma a x mode = roundReal fmt mode (Numerics.igamma p q) := by
  have h := LimitRounding.binary_eq_roundReal hfmt ha hx
    (igammaRule_denotes (signBit a) (signBit x) hp hq) mode hcertified
  rw [igamma, igammaChecked, h, zeroSign_igammaRule _ _ hp hq]

/-- A certified `igamma` of finite arguments `a > 0` and `x ≥ 0` meets the contract `RoundsTo` of
one rounding of `P (p, q)`, with a clear sign bit: the value is not negative. -/
theorem igamma_roundsTo (hfmt : fmt.isIEEE = true) {a x : Model fmt} {p q : ℚ}
    (ha : toRat? a = some p) (hx : toRat? x = some q) (hp : 0 < p) (hq : 0 ≤ q)
    (mode : IEEERoundingMode := .nearest) (hcertified : igammaCertified a x mode = true) :
    RoundsTo fmt mode (Numerics.igamma p q) false (igamma a x mode) := by
  have hreal : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hqreal : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h := LimitRounding.binary_roundsTo hfmt ha hx
    (igammaRule_denotes (signBit a) (signBit x) hp hq)
    (Or.inr (zeroSign_igammaRule _ _ hp hq)) mode hcertified
  rwa [decide_eq_false (not_lt.mpr (Numerics.igamma_nonneg hreal hqreal))] at h

/-- Finite operands with real values `a > 0` and `x ≥ 0` have such rational values. -/
theorem pos_and_nonneg_of_toReal {a x : Model fmt} {p q : ℚ} (ha : toRat? a = some p)
    (hx : toRat? x = some q) (hpos : 0 < toReal a) (hnonneg : 0 ≤ toReal x) : 0 < p ∧ 0 ≤ q := by
  rw [Algebraic.toReal_of_toRat?_eq_some ha] at hpos
  rw [Algebraic.toReal_of_toRat?_eq_some hx] at hnonneg
  exact ⟨by exact_mod_cast hpos, by exact_mod_cast hnonneg⟩

/--
**Every `igamma` in the domain is finite and accurate.** For an IEEE descriptor, finite
arguments `a > 0` and `x ≥ 0` and every direction, the result is finite and within
`u |v| + 2 η` of `v = P (a, x)`, certified or not.
-/
theorem igamma_finite_rounding (hfmt : fmt.isIEEE = true) {a x : Model fmt}
    (ha : isFinite a = true) (hx : isFinite x = true) (hpos : 0 < toReal a)
    (hnonneg : 0 ≤ toReal x) (mode : IEEERoundingMode := .nearest) :
    isFinite (igamma a x mode) = true ∧
      MixedError (toReal (igamma a x mode)) (Numerics.igamma (toReal a) (toReal x))
        (unitRoundoffIn fmt mode) (2 * underflowErrorIn fmt mode) :=
  LimitRounding.binary_toReal_finite_rounding (F := Numerics.igamma) hfmt mode ha hx
    (fun _ _ hp hq =>
      ⟨igammaRule_denotes _ _ (pos_and_nonneg_of_toReal hp hq hpos hnonneg).1
        (pos_and_nonneg_of_toReal hp hq hpos hnonneg).2,
      igammaRule_bounded _ _ (pos_and_nonneg_of_toReal hp hq hpos hnonneg).1
        (pos_and_nonneg_of_toReal hp hq hpos hnonneg).2⟩)
    (by simpa using one_le_toReal_posMaxFinite fmt)

/-- `igamma` of finite arguments `a > 0` and `x ≥ 0`, to nearest even, is within
`u |v| + 2 η` of `v = P (a, x)`, with or without a certificate. -/
@[roundoff_rule] theorem igamma_rounding (a x : Model fmt) (hfmt : fmt.isIEEE = true)
    (ha : isFinite a = true) (hx : isFinite x = true) (hpos : 0 < toReal a)
    (hnonneg : 0 ≤ toReal x) :
    MixedError (toReal (igamma a x)) (Numerics.igamma (toReal a) (toReal x))
      (unitRoundoffAt fmt) (2 * underflowErrorAt fmt) := by
  simpa using (igamma_finite_rounding hfmt ha hx hpos hnonneg .nearest).2

/-- The same bound as an absolute error. -/
@[roundoff_rule] theorem abs_toReal_igamma_sub_le (a x : Model fmt) (hfmt : fmt.isIEEE = true)
    (ha : isFinite a = true) (hx : isFinite x = true) (hpos : 0 < toReal a)
    (hnonneg : 0 ≤ toReal x) :
    |toReal (igamma a x) - Numerics.igamma (toReal a) (toReal x)| ≤
      unitRoundoffAt fmt * |Numerics.igamma (toReal a) (toReal x)| + 2 * underflowErrorAt fmt :=
  (igamma_rounding a x hfmt ha hx hpos hnonneg).bound

/-- `igamma` of finite arguments `a > 0` and `x ≥ 0` is finite. -/
@[roundoff_rule] theorem isFinite_igamma (a x : Model fmt) (hfmt : fmt.isIEEE = true)
    (ha : isFinite a = true) (hx : isFinite x = true) (hpos : 0 < toReal a)
    (hnonneg : 0 ≤ toReal x) : isFinite (igamma a x) = true :=
  (igamma_finite_rounding hfmt ha hx hpos hnonneg .nearest).1

/-! ## The upper function -/

/--
The rules of `Q (a, x)`: at finite `a > 0`, one at `x = 0` and the enclosures `Enclosure.igammac` of
`Q (a, x)`, a positive real, at `x > 0`. `Q (a, +∞) = +0` and `Q (+∞, x) = 1` for finite `a > 0` and
`x ≥ 0`. Every other pair is invalid. From enclosures the result is the real result rounded once
where it is certified, and within the bound of a limit rounding otherwise.
-/
def igammacRule : Operand → Operand → Rule
  | .finite _ a, .finite _ x =>
      if ha : 0 < a then
        if hx : 0 < x then
          .limit (Enclosure.igammac a x ha) ⟨_, Enclosure.converges_igammac ha hx⟩ (some false)
        else if x = 0 then .rational 1
        else .invalid
      else .invalid
  | .finite _ a, .infinite negative => if 0 < a ∧ negative = false then .zero false else .invalid
  | .infinite negative, .finite _ x => if negative = false ∧ 0 ≤ x then .rational 1 else .invalid
  | .infinite _, .infinite _ => .invalid

/--
`Q (a, x)` with its certificate: the value and a flag. For an IEEE descriptor and finite arguments
`a > 0` and `x ≥ 0`, a true flag makes the value `Q (a, x)` rounded once (`igammac_eq_roundReal`).
The rules of the special values return `true` too.
-/
def igammacChecked (a x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt × Bool :=
  binary igammacRule a x mode

/--
The regularized upper incomplete gamma function `Q (a, x) = 1 - P (a, x)`, rounded in the
direction `mode`.

For an IEEE descriptor, a finite `a > 0` and a finite `x ≥ 0`, a certified result is
`Numerics.igammac a x` rounded once (`igammac_eq_roundReal`), also where it is far below the
least positive number, and every result is finite and within `u |v| + 2 η` of it
(`igammac_finite_rounding`).
-/
def igammac (a x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt :=
  (igammacChecked a x mode).1

/--
The flag of `igammacChecked`: for an IEEE descriptor and finite arguments `a > 0` and `x ≥ 0`,
`true` makes `igammac a x mode` `Q (a, x)` rounded once.
-/
def igammacCertified (a x : Model fmt) (mode : IEEERoundingMode := .nearest) : Bool :=
  (igammacChecked a x mode).2

/-- At finite operands `a > 0` and `x ≥ 0` the rule of `Q` delivers `Numerics.igammac a x`. -/
theorem igammacRule_denotes (sa sx : Bool) {a x : ℚ} (ha : 0 < a) (hx : 0 ≤ x) :
    (igammacRule (.finite sa a) (.finite sx x)).Denotes (Numerics.igammac a x) := by
  have hreal : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hxreal : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  simp only [igammacRule, ha, ↓reduceDIte]
  split_ifs with hpos hzero
  · exact ⟨Enclosure.converges_igammac ha hpos,
      AlgebraicRounding.signOf_of_pos (Numerics.igammac_pos hreal hxreal)⟩
  · change Numerics.igammac (a : ℝ) (x : ℝ) = ((1 : ℚ) : ℝ)
    rw [hzero, Rat.cast_zero, Numerics.igammac, Numerics.igamma_zero]
    norm_num
  · exact absurd (lt_of_le_of_ne hx (Ne.symm hzero)) hpos

/-- The rule of `Q` at finite operands `a > 0` and `x ≥ 0` stays within one in magnitude. -/
theorem igammacRule_bounded (sa sx : Bool) {a x : ℚ} (ha : 0 < a) (hx : 0 ≤ x) :
    (igammacRule (.finite sa a) (.finite sx x)).Bounded 1 := by
  simp only [igammacRule, ha, ↓reduceDIte]
  split_ifs with hpos hzero
  · exact fun n =>
      ⟨by linarith [(Enclosure.igammac_bounds a x ha n).1], (Enclosure.igammac_bounds a x ha n).2⟩
  · change |(1 : ℚ)| ≤ 1
    rw [abs_one]
  · exact absurd (lt_of_le_of_ne hx (Ne.symm hzero)) hpos

/--
**A certified `igammac` is correctly rounded.** For an IEEE descriptor and finite arguments with
the exact values `p > 0` and `q ≥ 0`, a certified result is `Q (p, q)` rounded once in the
direction `mode`.
-/
theorem igammac_eq_roundReal (hfmt : fmt.isIEEE = true) {a x : Model fmt} {p q : ℚ}
    (ha : toRat? a = some p) (hx : toRat? x = some q) (hp : 0 < p) (hq : 0 ≤ q)
    (mode : IEEERoundingMode := .nearest) (hcertified : igammacCertified a x mode = true) :
    igammac a x mode = roundReal fmt mode (Numerics.igammac p q) := by
  have hreal : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hqreal : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h := LimitRounding.binary_eq_roundReal hfmt ha hx
    (igammacRule_denotes (signBit a) (signBit x) hp hq) mode hcertified
  rw [igammac, igammacChecked, h]
  exact roundReal_of_ne_zero fmt mode (Numerics.igammac_pos hreal hqreal).ne' _

/-- A certified `igammac` of finite arguments `a > 0` and `x ≥ 0` meets the contract `RoundsTo`
of one rounding of `Q (p, q)`, with a clear sign bit: the value is positive. -/
theorem igammac_roundsTo (hfmt : fmt.isIEEE = true) {a x : Model fmt} {p q : ℚ}
    (ha : toRat? a = some p) (hx : toRat? x = some q) (hp : 0 < p) (hq : 0 ≤ q)
    (mode : IEEERoundingMode := .nearest) (hcertified : igammacCertified a x mode = true) :
    RoundsTo fmt mode (Numerics.igammac p q) false (igammac a x mode) := by
  have hreal : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hqreal : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hpositive := Numerics.igammac_pos hreal hqreal
  have h := LimitRounding.binary_roundsTo hfmt ha hx
    (igammacRule_denotes (signBit a) (signBit x) hp hq) (Or.inl hpositive.ne') mode hcertified
  rwa [decide_eq_false (not_lt.mpr hpositive.le)] at h

/--
**Every `igammac` in the domain is finite and accurate.** For an IEEE descriptor, finite
arguments `a > 0` and `x ≥ 0` and every direction, the result is finite and within
`u |v| + 2 η` of `v = Q (a, x)`, certified or not.
-/
theorem igammac_finite_rounding (hfmt : fmt.isIEEE = true) {a x : Model fmt}
    (ha : isFinite a = true) (hx : isFinite x = true) (hpos : 0 < toReal a)
    (hnonneg : 0 ≤ toReal x) (mode : IEEERoundingMode := .nearest) :
    isFinite (igammac a x mode) = true ∧
      MixedError (toReal (igammac a x mode)) (Numerics.igammac (toReal a) (toReal x))
        (unitRoundoffIn fmt mode) (2 * underflowErrorIn fmt mode) :=
  LimitRounding.binary_toReal_finite_rounding (F := Numerics.igammac) hfmt mode ha hx
    (fun _ _ hp hq =>
      ⟨igammacRule_denotes _ _ (pos_and_nonneg_of_toReal hp hq hpos hnonneg).1
        (pos_and_nonneg_of_toReal hp hq hpos hnonneg).2,
      igammacRule_bounded _ _ (pos_and_nonneg_of_toReal hp hq hpos hnonneg).1
        (pos_and_nonneg_of_toReal hp hq hpos hnonneg).2⟩)
    (by simpa using one_le_toReal_posMaxFinite fmt)

/-- `igammac` of finite arguments `a > 0` and `x ≥ 0`, to nearest even, is within
`u |v| + 2 η` of `v = Q (a, x)`, with or without a certificate. -/
@[roundoff_rule] theorem igammac_rounding (a x : Model fmt) (hfmt : fmt.isIEEE = true)
    (ha : isFinite a = true) (hx : isFinite x = true) (hpos : 0 < toReal a)
    (hnonneg : 0 ≤ toReal x) :
    MixedError (toReal (igammac a x)) (Numerics.igammac (toReal a) (toReal x))
      (unitRoundoffAt fmt) (2 * underflowErrorAt fmt) := by
  simpa using (igammac_finite_rounding hfmt ha hx hpos hnonneg .nearest).2

/-- The same bound as an absolute error. -/
@[roundoff_rule] theorem abs_toReal_igammac_sub_le (a x : Model fmt) (hfmt : fmt.isIEEE = true)
    (ha : isFinite a = true) (hx : isFinite x = true) (hpos : 0 < toReal a)
    (hnonneg : 0 ≤ toReal x) :
    |toReal (igammac a x) - Numerics.igammac (toReal a) (toReal x)| ≤
      unitRoundoffAt fmt * |Numerics.igammac (toReal a) (toReal x)| + 2 * underflowErrorAt fmt :=
  (igammac_rounding a x hfmt ha hx hpos hnonneg).bound

/-- `igammac` of finite arguments `a > 0` and `x ≥ 0` is finite. -/
@[roundoff_rule] theorem isFinite_igammac (a x : Model fmt) (hfmt : fmt.isIEEE = true)
    (ha : isFinite a = true) (hx : isFinite x = true) (hpos : 0 < toReal a)
    (hnonneg : 0 ≤ toReal x) : isFinite (igammac a x) = true :=
  (igammac_finite_rounding hfmt ha hx hpos hnonneg .nearest).1

end Model
end FloatLib.Floats.Formats.BinaryInterchange
