/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLib.Tactic.Roundoff.Extension -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Limit.Proof
public import FloatLib.Numerics.Enclosure.Special.Erfcx
public import FloatLib.Numerics.ErrorBound.Algebra
public import FloatLib.Numerics.MixedError.Basic
public import FloatLib.Tactic.Roundoff.Extension

/-!
# The scaled complementary error function

`Model.erfcx x mode` is `Numerics.erfcx x = exp (x²) erfc x` for every binary `FloatFormat` and
every rounding direction. It is a function of `LimitRounding`: the real result is known by the
convergent enclosures `Enclosure.erfcx`, and it is rounded once when an enclosure decides the
rounding.

For an IEEE descriptor and a finite argument:

* `erfcx_eq_roundReal`: a certified result (`erfcxCertified`) is `erfcx x` rounded once in the
  direction `mode`. `erfcx_roundsTo` states it as the contract `RoundsTo`.
* `erfcx_finite_rounding`: where `erfcx x` is at least half of `limitTolerance fmt` below the
  largest finite number, the result is finite and within `u |v| + 2 η` of it, in every
  direction, certified or not. `erfcx_finite_rounding_of_nonneg`: that holds at every
  nonnegative argument in a format whose largest finite number is at least two, since
  `erfcx x ≤ 1` there.
* `erfcx_rounding`, `abs_toReal_erfcx_sub_le`: a finite result to nearest even is within
  `u |v| + 2 η`, as rules that `roundoff` reads in its mixed and its absolute analysis.
  `isFinite_erfcx_of_mixedError` gives the finiteness from an enclosure of the real result that
  stays one below the largest finite number. `erfcx_error` and `MixedError.erfcx` propagate the
  error of a computed argument with the slope `erfcxSlope m = 4 m exp (m²) + 2 / √π`, where `m`
  is how far the smaller of the two arguments is below zero: `2 / √π` between nonnegative
  arguments.

Special values: `erfcx 0 = 1`, `erfcx (+∞) = +0`, `erfcx (-∞) = +∞`, and a NaN gives that NaN
quieted.

At a large positive argument the result is about `1 / (√π x)`, and the asymptotic expansion
makes its evaluation cheap. At a negative argument the result is about `2 exp (x²)`. It
overflows soon, and the evaluation still computes `exp (x²)`, so it is meant for arguments
above about `-10 ^ 4`. The theorems hold at every finite argument.
-/

@[expose] public section

namespace FloatLib.Numerics

/-- The scaled complementary error function amplifies the error of its argument by at most
`erfcxSlope m`, where `m` is how far the smaller of the computed and the exact argument is below
zero. -/
@[roundoff_rule] theorem erfcx_error {a x result inputError localError : ℝ}
    (hinput : |a - x| ≤ inputError) (hlocal : |result - erfcx a| ≤ localError) :
    |result - erfcx x| ≤ erfcxSlope (max 0 (-min a x)) * inputError + localError :=
  compose_error hlocal ((abs_erfcx_sub_erfcx_le a x).trans
    (mul_le_mul_of_nonneg_left hinput (erfcxSlope_nonneg (le_max_left _ _))))

/-- The scaled complementary error function turns a mixed error of its argument into the
absolute error `erfcxSlope m (r |x₀| + a)`, where `m` is how far the smaller of the two
arguments is below zero. -/
@[roundoff_rule] theorem MixedError.erfcx {x x₀ r a : ℝ} (h : MixedError x x₀ r a) :
    MixedError (Numerics.erfcx x) (Numerics.erfcx x₀) 0
      (erfcxSlope (max 0 (-min x x₀)) * (r * |x₀| + a)) :=
  MixedError.of_abs_sub_le ((abs_erfcx_sub_erfcx_le x x₀).trans
    (mul_le_mul_of_nonneg_left h.bound (erfcxSlope_nonneg (le_max_left _ _))))

end FloatLib.Numerics

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Numerics
open ComparisonRounding (Operand)
open LimitRounding (Rule unary)

variable {fmt : FloatFormat}

/--
The rules of the scaled complementary error function: `erfcx 0 = 1`, `erfcx (+∞) = +0`,
`erfcx (-∞) = +∞`, and at every other finite operand the enclosures `Enclosure.erfcx` of `erfcx x`,
a positive real. From enclosures the result is the real result rounded once where it is certified,
and within the bound of a limit rounding otherwise.
-/
def erfcxRule : Operand → Rule
  | .finite _ value =>
      if value = 0 then .rational 1
      else .limit (Enclosure.erfcx value) ⟨_, Enclosure.converges_erfcx value⟩ (some false)
  | .infinite negative => if negative then .infinity false else .zero false

/--
The scaled complementary error function with its certificate: the value and a flag. For an IEEE
descriptor and a finite argument, a true flag makes the value `erfcx x` rounded once
(`erfcx_eq_roundReal`). The rules of the special values return `true` too.
-/
def erfcxChecked (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt × Bool :=
  unary erfcxRule x mode

/--
The scaled complementary error function `erfcx x = exp (x²) erfc x`, rounded in the direction
`mode`.

For an IEEE descriptor and a finite argument, a certified result is `Numerics.erfcx x` rounded
once (`erfcx_eq_roundReal`), and a finite result to nearest is within `u |v| + 2 η` of it
(`erfcx_rounding`). `erfcx 0 = 1`, `erfcx (+∞) = +0`, `erfcx (-∞) = +∞`, and a NaN gives that
NaN quieted.
-/
def erfcx (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt :=
  (erfcxChecked x mode).1

/--
The flag of `erfcxChecked`: for an IEEE descriptor and a finite argument, `true` makes
`erfcx x mode` `erfcx x` rounded once.
-/
def erfcxCertified (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Bool :=
  (erfcxChecked x mode).2

/-- At every finite operand the rule of the scaled complementary error function delivers
`erfcx` of its value. -/
theorem erfcxRule_denotes (negative : Bool) (q : ℚ) :
    (erfcxRule (.finite negative q)).Denotes (Numerics.erfcx q) := by
  simp only [erfcxRule]
  split_ifs with hq
  · change Numerics.erfcx (q : ℝ) = ((1 : ℚ) : ℝ)
    rw [hq, Rat.cast_zero, Numerics.erfcx_zero, Rat.cast_one]
  · exact ⟨Enclosure.converges_erfcx q, AlgebraicRounding.signOf_of_pos (Numerics.erfcx_pos _)⟩

/--
**A certified `erfcx` is correctly rounded.** For an IEEE descriptor and a finite argument with
the exact value `q`, a certified result is `erfcx q` rounded once in the direction `mode`.
-/
theorem erfcx_eq_roundReal (hfmt : fmt.isIEEE = true) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (mode : IEEERoundingMode := .nearest)
    (hcertified : erfcxCertified x mode = true) :
    erfcx x mode = roundReal fmt mode (Numerics.erfcx q) := by
  have h := LimitRounding.unary_eq_roundReal hfmt hq (erfcxRule_denotes (signBit x) q) mode
    hcertified
  rw [erfcx, erfcxChecked, h]
  exact roundReal_of_ne_zero fmt mode (Numerics.erfcx_pos _).ne' _

/-- A certified `erfcx` of a finite argument meets the contract `RoundsTo` of one rounding of
`erfcx q`, with a clear sign bit: the value is positive. -/
theorem erfcx_roundsTo (hfmt : fmt.isIEEE = true) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (mode : IEEERoundingMode := .nearest)
    (hcertified : erfcxCertified x mode = true) :
    RoundsTo fmt mode (Numerics.erfcx q) false (erfcx x mode) := by
  have hpos := Numerics.erfcx_pos (q : ℝ)
  have h := LimitRounding.unary_roundsTo hfmt hq (erfcxRule_denotes (signBit x) q)
    (Or.inl hpos.ne') mode hcertified
  rwa [decide_eq_false (not_lt.mpr hpos.le)] at h

/--
**Every `erfcx` within the range is finite and accurate.** For an IEEE descriptor, a finite
argument and every direction: where `erfcx x` is at least half of `limitTolerance fmt` below the
largest finite number, the result is finite and within `u |v| + 2 η` of it, certified or not.
-/
theorem erfcx_finite_rounding (hfmt : fmt.isIEEE = true) {x : Model fmt}
    (hx : isFinite x = true)
    (hrange : Numerics.erfcx (toReal x) + (AlgebraicRounding.limitTolerance fmt : ℝ) / 2 ≤
      toReal (posMaxFinite fmt))
    (mode : IEEERoundingMode := .nearest) :
    isFinite (erfcx x mode) = true ∧
      MixedError (toReal (erfcx x mode)) (Numerics.erfcx (toReal x)) (unitRoundoffIn fmt mode)
        (2 * underflowErrorIn fmt mode) :=
  LimitRounding.unary_toReal_finite_rounding (F := Numerics.erfcx) hfmt mode hx
    (fun q _ => erfcxRule_denotes (signBit x) q)
    (by rwa [abs_of_pos (Numerics.erfcx_pos _)])

/--
**Every `erfcx` of a nonnegative argument is finite and accurate.** For an IEEE descriptor whose
largest finite number is at least two, a finite nonnegative argument and every direction, the
result is finite and within `u |v| + 2 η` of `v = erfcx x`, certified or not.
-/
theorem erfcx_finite_rounding_of_nonneg (hfmt : fmt.isIEEE = true) {x : Model fmt}
    (hx : isFinite x = true) (hnonneg : 0 ≤ toReal x) (hrange : 2 ≤ toReal (posMaxFinite fmt))
    (mode : IEEERoundingMode := .nearest) :
    isFinite (erfcx x mode) = true ∧
      MixedError (toReal (erfcx x mode)) (Numerics.erfcx (toReal x)) (unitRoundoffIn fmt mode)
        (2 * underflowErrorIn fmt mode) := by
  have hvalue := Numerics.erfcx_le_one hnonneg
  have htolerance := AlgebraicRounding.limitTolerance_le_one fmt
  exact erfcx_finite_rounding hfmt hx (by linarith) mode

/-- A finite `erfcx` of a finite argument, to nearest even, is within `u |v| + 2 η` of
`v = erfcx x`, with or without a certificate. -/
@[roundoff_rule] theorem erfcx_rounding (x : Model fmt) (hfmt : fmt.isIEEE = true)
    (hx : isFinite x = true) (hout : isFinite (erfcx x) = true) :
    MixedError (toReal (erfcx x)) (Numerics.erfcx (toReal x)) (unitRoundoffAt fmt)
      (2 * underflowErrorAt fmt) :=
  LimitRounding.unary_toReal_rounding (F := Numerics.erfcx) hfmt hx
    (fun q _ => erfcxRule_denotes (signBit x) q) hout

/-- The same bound as an absolute error, for the absolute analysis of `roundoff`. -/
@[roundoff_rule] theorem abs_toReal_erfcx_sub_le (x : Model fmt) (hfmt : fmt.isIEEE = true)
    (hx : isFinite x = true) (hout : isFinite (erfcx x) = true) :
    |toReal (erfcx x) - Numerics.erfcx (toReal x)| ≤
      unitRoundoffAt fmt * |Numerics.erfcx (toReal x)| + 2 * underflowErrorAt fmt :=
  (erfcx_rounding x hfmt hx hout).bound

/-- `erfcx` of a finite argument is finite when an enclosure of `erfcx x` stays one below the
largest finite number. -/
@[roundoff_rule] theorem isFinite_erfcx_of_mixedError (x : Model fmt) (hfmt : fmt.isIEEE = true)
    (hx : isFinite x = true) {x₀ r a : ℝ}
    (bound : MixedError (Numerics.erfcx (toReal x)) x₀ r a)
    (range : (1 + r) * |x₀| + a + 1 ≤ toReal (posMaxFinite fmt)) :
    isFinite (erfcx x) = true :=
  LimitRounding.isFinite_unary_of_mixedError (F := Numerics.erfcx) hfmt hx
    (fun q _ => erfcxRule_denotes (signBit x) q) bound range

end Model
end FloatLib.Floats.Formats.BinaryInterchange
