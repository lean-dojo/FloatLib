/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLib.Tactic.Roundoff.Extension -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Limit.Proof
public import FloatLib.Numerics.Enclosure.Special.ErfInv
public import FloatLib.Numerics.ErrorBound.Algebra
public import FloatLib.Numerics.MixedError.Basic
public import FloatLib.Tactic.Roundoff.Extension

/-!
# The inverse error function

`Model.erfInv x mode` is the inverse error function `Numerics.erfInv`, Mathlib's
`Function.invFun` of `Numerics.erf`, for every binary `FloatFormat` and every rounding
direction. It is a function of `LimitRounding`: the real result is known by the convergent
enclosures `Enclosure.erfInv`, which search for it with enclosures of `erf`, and it is rounded
once when an enclosure decides the rounding.

For an IEEE descriptor and a finite argument of magnitude below one:

* `erfInv_eq_roundReal`: a certified result (`erfInvCertified`) is `erfInv x` rounded once in
  the direction `mode`. `erfInv_roundsTo` states it as the contract `RoundsTo` for a nonzero
  argument, with the sign of the argument; at a zero the result is the zero of its sign.
* `erfInv_finite_rounding`: where `|erfInv x|` is at least half of `limitTolerance fmt` below
  the largest finite number, the result is finite and within `u |v| + 2 η` of `v = erfInv x`, in
  every direction, certified or not.
* `erfInv_rounding`, `abs_toReal_erfInv_sub_le`, `isFinite_erfInv_of_mixedError`: the bound of a
  finite result to nearest even, as rules that `roundoff` reads, and its finiteness from an
  enclosure of the real result. `erfInv_error` and `MixedError.erfInv` propagate the error of a
  computed argument with the slope bound `3 / (1 - max |a| |x|)`.

Special values: `erfInv (±0) = ±0`, `erfInv (±1) = ±∞`, `Model.invalidResult` (the default NaN, or
`+0` in a format without a NaN) at a magnitude above one
and at the infinities, and a NaN gives that NaN quieted. A format without infinities gives
`nativeOverflow` in the place of `±∞`: its NaN, or its largest finite value of that sign when it
has neither. The divide-by-zero flag at `±1` is not modelled.
-/

@[expose] public section

namespace FloatLib.Numerics

/-- The inverse error function amplifies the error of its argument by at most
`3 / (1 - max |a| |x|)`, for a computed and an exact argument of magnitude below one. -/
@[roundoff_rule] theorem erfInv_error {a x result inputError localError : ℝ} (ha : |a| < 1)
    (hx : |x| < 1) (hinput : |a - x| ≤ inputError)
    (hlocal : |result - erfInv a| ≤ localError) :
    |result - erfInv x| ≤ 3 / (1 - max |a| |x|) * inputError + localError :=
  compose_error hlocal ((abs_erfInv_sub_erfInv_le ha hx).trans
    (mul_le_mul_of_nonneg_left hinput
      (div_nonneg (by norm_num) (sub_nonneg.mpr (max_lt ha hx).le))))

/-- The inverse error function turns a mixed error of an argument of magnitude below one into
the absolute error `3 / (1 - max |x| |x₀|) (r |x₀| + a)`. -/
@[roundoff_rule] theorem MixedError.erfInv {x x₀ r a : ℝ} (h : MixedError x x₀ r a)
    (hx : |x| < 1) (hx₀ : |x₀| < 1) :
    MixedError (Numerics.erfInv x) (Numerics.erfInv x₀) 0
      (3 / (1 - max |x| |x₀|) * (r * |x₀| + a)) :=
  MixedError.of_abs_sub_le ((abs_erfInv_sub_erfInv_le hx hx₀).trans
    (mul_le_mul_of_nonneg_left h.bound
      (div_nonneg (by norm_num) (sub_nonneg.mpr (max_lt hx hx₀).le))))

end FloatLib.Numerics

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Numerics
open ComparisonRounding (Operand)
open LimitRounding (Rule unary)

variable {fmt : FloatFormat}

/--
The rules of the inverse error function: `erfInv (±0) = ±0`, `erfInv (±1) = ±∞` (`nativeOverflow` in
a format without infinities), the invalid result at a magnitude above one and at an infinity, and at
every other operand the enclosures `Enclosure.erfInv` of `erfInv x`. From enclosures the result is
the real result rounded once where it is certified, and within the bound of a limit rounding
otherwise.
-/
def erfInvRule : Operand → Rule
  | .finite negative value =>
      if value = 0 then .zero negative
      else if h : |value| < 1 then
        .limit (Enclosure.erfInv value) ⟨_, Enclosure.converges_erfInv h⟩
          (some (decide (value < 0)))
      else if |value| = 1 then .infinity (decide (value < 0))
      else .invalid
  | .infinite _ => .invalid

/--
The inverse error function with its certificate: the value and a flag. For an IEEE descriptor and a
finite argument of magnitude below one, a true flag makes the value `erfInv x` rounded once
(`erfInv_eq_roundReal`). The rules of the special values return `true` too.
-/
def erfInvChecked (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt × Bool :=
  unary erfInvRule x mode

/--
The inverse error function `erfInv x`, rounded in the direction `mode`.

For an IEEE descriptor and a finite argument of magnitude below one, a certified result is
`Numerics.erfInv x`, the inverse of `Numerics.erf`, rounded once (`erfInv_eq_roundReal`), and a
finite result to nearest is within `u |v| + 2 η` of it (`erfInv_rounding`).
`erfInv (±0) = ±0`, `erfInv (±1) = ±∞` (`nativeOverflow` in a format without infinities), and the
result at a magnitude above one is `Model.invalidResult`: the default NaN, or `+0` in a format
without a NaN.
-/
def erfInv (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt :=
  (erfInvChecked x mode).1

/--
The flag of `erfInvChecked`: for an IEEE descriptor and a finite argument of magnitude below one,
`true` makes `erfInv x mode` `erfInv x` rounded once.
-/
def erfInvCertified (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Bool :=
  (erfInvChecked x mode).2

/-- At every finite operand of magnitude below one, the rule of the inverse error function
delivers `Numerics.erfInv q`. -/
theorem erfInvRule_denotes (negative : Bool) {q : ℚ} (hq : |q| < 1) :
    (erfInvRule (.finite negative q)).Denotes (Numerics.erfInv q) := by
  have hreal : |(q : ℝ)| < 1 := by
    have h := Rat.cast_lt (K := ℝ).mpr hq
    push_cast at h
    exact h
  simp only [erfInvRule, hq, ↓reduceDIte]
  split_ifs with hzero
  · change Numerics.erfInv (q : ℝ) = 0
    rw [hzero, Rat.cast_zero, Numerics.erfInv_zero]
  · refine ⟨Enclosure.converges_erfInv hq, ?_⟩
    rcases lt_or_gt_of_ne hzero with hneg | hpos
    · rw [decide_eq_true hneg]
      exact AlgebraicRounding.signOf_of_neg
        ((Numerics.erfInv_neg_iff hreal).mpr (by exact_mod_cast hneg))
    · rw [decide_eq_false (not_lt.mpr hpos.le)]
      exact AlgebraicRounding.signOf_of_pos
        ((Numerics.erfInv_pos_iff hreal).mpr (by exact_mod_cast hpos))

/-- A finite operand whose real value is below one in magnitude has a rational value below one
in magnitude. -/
private theorem abs_lt_one_of_toReal {x : Model fmt} {q : ℚ} (hq : toRat? x = some q)
    (hx : |toReal x| < 1) : |q| < 1 := by
  rw [Algebraic.toReal_of_toRat?_eq_some hq] at hx
  have h : ((|q| : ℚ) : ℝ) < ((1 : ℚ) : ℝ) := by
    push_cast
    exact hx
  exact Rat.cast_lt.mp h

/--
**A certified `erfInv` is correctly rounded.** For an IEEE descriptor and a finite argument with
the exact value `q` of magnitude below one, a certified result is `Numerics.erfInv q` rounded
once in the direction `mode`, with the sign of the argument on a zero.
-/
theorem erfInv_eq_roundReal (hfmt : fmt.isIEEE = true) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (hmagnitude : |q| < 1) (mode : IEEERoundingMode := .nearest)
    (hcertified : erfInvCertified x mode = true) :
    erfInv x mode = roundReal fmt mode (Numerics.erfInv q) (signBit x) := by
  have hreal : |(q : ℝ)| < 1 := by
    have h := Rat.cast_lt (K := ℝ).mpr hmagnitude
    push_cast at h
    exact h
  have h := LimitRounding.unary_eq_roundReal hfmt hq (erfInvRule_denotes (signBit x) hmagnitude)
    mode hcertified
  rw [erfInv, erfInvChecked, h]
  by_cases hzero : q = 0
  · simp [erfInvRule, hzero, Rule.zeroSign]
  · have hne : Numerics.erfInv (q : ℝ) ≠ 0 := fun hvalue =>
      hzero (by exact_mod_cast (Numerics.erfInv_eq_zero_iff hreal).mp hvalue)
    exact (roundReal_of_ne_zero fmt mode hne _).trans (roundReal_of_ne_zero fmt mode hne _).symm

/-- A certified `erfInv` of a nonzero finite argument of magnitude below one meets the contract
`RoundsTo` of one rounding of `erfInv q`, with the sign of the argument. -/
theorem erfInv_roundsTo (hfmt : fmt.isIEEE = true) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (hne : q ≠ 0) (hmagnitude : |q| < 1)
    (mode : IEEERoundingMode := .nearest) (hcertified : erfInvCertified x mode = true) :
    RoundsTo fmt mode (Numerics.erfInv q) (decide (q < 0)) (erfInv x mode) := by
  have hreal : |(q : ℝ)| < 1 := by
    have h := Rat.cast_lt (K := ℝ).mpr hmagnitude
    push_cast at h
    exact h
  have hvalue : Numerics.erfInv (q : ℝ) ≠ 0 := fun hzero =>
    hne (by exact_mod_cast (Numerics.erfInv_eq_zero_iff hreal).mp hzero)
  have h := LimitRounding.unary_roundsTo hfmt hq (erfInvRule_denotes (signBit x) hmagnitude)
    (Or.inl hvalue) mode hcertified
  have hsign : decide (Numerics.erfInv (q : ℝ) < 0) = decide (q < 0) := by
    rw [decide_eq_decide, Numerics.erfInv_neg_iff hreal]
    exact_mod_cast Iff.rfl
  rwa [hsign] at h

/--
**Every `erfInv` within the range is finite and accurate.** For an IEEE descriptor, a finite
argument of magnitude below one, and every direction: where `erfInv x` is at least half of
`limitTolerance fmt` below the largest finite number in magnitude, the result is finite and
within `u |v| + 2 η` of it, certified or not.
-/
theorem erfInv_finite_rounding (hfmt : fmt.isIEEE = true) {x : Model fmt}
    (hx : isFinite x = true) (hmagnitude : |toReal x| < 1)
    (hrange : |Numerics.erfInv (toReal x)| +
      (AlgebraicRounding.limitTolerance fmt : ℝ) / 2 ≤ toReal (posMaxFinite fmt))
    (mode : IEEERoundingMode := .nearest) :
    isFinite (erfInv x mode) = true ∧
      MixedError (toReal (erfInv x mode)) (Numerics.erfInv (toReal x))
        (unitRoundoffIn fmt mode) (2 * underflowErrorIn fmt mode) :=
  LimitRounding.unary_toReal_finite_rounding (F := Numerics.erfInv) hfmt mode hx
    (fun _ hq => erfInvRule_denotes (signBit x) (abs_lt_one_of_toReal hq hmagnitude)) hrange

/-- A finite `erfInv` of a finite argument of magnitude below one, to nearest even, is within
`u |v| + 2 η` of `v = erfInv x`, with or without a certificate. -/
@[roundoff_rule] theorem erfInv_rounding (x : Model fmt) (hfmt : fmt.isIEEE = true)
    (hx : isFinite x = true) (hmagnitude : |toReal x| < 1)
    (hout : isFinite (erfInv x) = true) :
    MixedError (toReal (erfInv x)) (Numerics.erfInv (toReal x)) (unitRoundoffAt fmt)
      (2 * underflowErrorAt fmt) :=
  LimitRounding.unary_toReal_rounding (F := Numerics.erfInv) hfmt hx
    (fun _ hq => erfInvRule_denotes (signBit x) (abs_lt_one_of_toReal hq hmagnitude)) hout

/-- The same bound as an absolute error, for the absolute analysis of `roundoff`. -/
@[roundoff_rule] theorem abs_toReal_erfInv_sub_le (x : Model fmt) (hfmt : fmt.isIEEE = true)
    (hx : isFinite x = true) (hmagnitude : |toReal x| < 1)
    (hout : isFinite (erfInv x) = true) :
    |toReal (erfInv x) - Numerics.erfInv (toReal x)| ≤
      unitRoundoffAt fmt * |Numerics.erfInv (toReal x)| + 2 * underflowErrorAt fmt :=
  (erfInv_rounding x hfmt hx hmagnitude hout).bound

/-- `erfInv` of a finite argument of magnitude below one is finite when an enclosure of
`erfInv x` stays one below the largest finite number. -/
@[roundoff_rule] theorem isFinite_erfInv_of_mixedError (x : Model fmt)
    (hfmt : fmt.isIEEE = true) (hx : isFinite x = true) (hmagnitude : |toReal x| < 1)
    {x₀ r a : ℝ} (bound : MixedError (Numerics.erfInv (toReal x)) x₀ r a)
    (range : (1 + r) * |x₀| + a + 1 ≤ toReal (posMaxFinite fmt)) :
    isFinite (erfInv x) = true :=
  LimitRounding.isFinite_unary_of_mixedError (F := Numerics.erfInv) hfmt hx
    (fun _ hq => erfInvRule_denotes (signBit x) (abs_lt_one_of_toReal hq hmagnitude)) bound range

end Model
end FloatLib.Floats.Formats.BinaryInterchange
