/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLib.Tactic.Roundoff.Extension -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Limit.Proof
public import FloatLib.Numerics.Enclosure.Special.Bessel
public import FloatLib.Numerics.ErrorBound.Algebra
public import FloatLib.Numerics.MixedError.Basic
public import FloatLib.Tactic.Roundoff.Extension

/-!
# The Bessel functions of the first kind, of natural order

`Model.besselJ order x mode` and `Model.besselI order x mode` are the Bessel function `J_n` and
the modified Bessel function `I_n` for every natural order, every binary `FloatFormat` and
every rounding direction. The real functions are `Numerics.besselJ`, the real part of Mathlib's
`Complex.besselJ`, and `Numerics.besselI`. Both are functions of `LimitRounding`: the real
result is known by the convergent enclosures `Enclosure.besselJ` and `Enclosure.besselI`, which
are hypergeometric series, and it is rounded once when an enclosure decides the rounding.

For an IEEE descriptor and a finite argument, with `F` for either function:

* `besselJ_eq_roundReal`, `besselI_eq_roundReal`: a certified result at a nonzero argument is
  the real result rounded once in the direction `mode`. `besselJ_roundsTo` and
  `besselI_roundsTo` state it as the contract `RoundsTo`.
* `besselJ_finite_rounding`, `besselI_finite_rounding`: where the real result is at least half
  of `limitTolerance fmt` below the largest finite number in magnitude, the result is finite and
  within `u |v| + 2 η` of it, in every direction, certified or not.
* `besselJ_rounding`, `abs_toReal_besselJ_sub_le`, `isFinite_besselJ_of_mixedError` and the same
  three for `I`: the bound of a finite result to nearest even, as rules that `roundoff` reads,
  and the finiteness from an enclosure of the real result that stays one below the largest
  finite number. `besselJ_error`, `besselI_error`, `MixedError.besselJ` and `MixedError.besselI`
  propagate the error of a computed argument with the slope bound `Numerics.besselSlope`.

Special values: `J_0 (±0) = I_0 (±0) = 1`, and for an order `n ≥ 1` both functions return a zero
at a zero, negative for `-0` and an odd order. `J_n (±∞)` is a zero with that sign, and
`I_n (±∞)` an infinity with it. A NaN gives that NaN quieted.

`Model.besselIe order x mode` is the exponentially scaled function
`Numerics.besselIe n x = exp (-|x|) I_n x`, known by the enclosures `Enclosure.besselIe`. It has
`besselIe_eq_roundReal` and `besselIe_roundsTo` in the same way. The real function stays within
one in magnitude, so in a format whose largest finite number is at least two every result of a
finite argument is finite and within `u |v| + 2 η` (`besselIe_finite_rounding`), and the rules
of `roundoff` have no premise on the range: `besselIe_rounding`, `abs_toReal_besselIe_sub_le`,
`isFinite_besselIe`, with `besselIe_error` and `MixedError.besselIe` for the error of a
computed argument, which the function amplifies by at most two. At a zero it is as `I_n`, and
at an infinity it is a zero with the sign of `x ^ n`.

The series of `J_n` alternates with terms as large as `exp |x|`, and the series of `I_n` has
about `|x|` terms before it decays, and both enclosures scale the series by the exact rational
`(x / 2) ^ n / n!` (`Enclosure.besselFactor`). Its numerator has up to `n` times the bits of the
numerator of `x`, and its denominator up to `n` times the bits of twice the denominator of `x`
plus the bits of `n!`, about `n log₂ n`: at `x = 2` the factor is `1 / n!`. So the evaluation on
the series is meant for arguments and orders of moderate size: at a finite nonzero argument,
however small, an order in the billions builds a rational too large for memory and stops Lean.
A zero, an infinity and a NaN give the special values above, with neither factor nor series. The
theorems hold at every finite argument and every natural order.
-/

@[expose] public section

namespace FloatLib.Numerics

/-- `J_n` amplifies the error of its argument by at most `besselSlope n (max |a| |x|)`. -/
@[roundoff_rule] theorem besselJ_error {a x result inputError localError : ℝ} (n : ℕ)
    (hinput : |a - x| ≤ inputError) (hlocal : |result - besselJ n a| ≤ localError) :
    |result - besselJ n x| ≤ besselSlope n (max |a| |x|) * inputError + localError :=
  compose_error hlocal ((abs_besselJ_sub_besselJ_le n a x).trans
    (mul_le_mul_of_nonneg_left hinput
      (besselSlope_nonneg n ((abs_nonneg a).trans (le_max_left _ _)))))

/-- `I_n` amplifies the error of its argument by at most `besselSlope n (max |a| |x|)`. -/
@[roundoff_rule] theorem besselI_error {a x result inputError localError : ℝ} (n : ℕ)
    (hinput : |a - x| ≤ inputError) (hlocal : |result - besselI n a| ≤ localError) :
    |result - besselI n x| ≤ besselSlope n (max |a| |x|) * inputError + localError :=
  compose_error hlocal ((abs_besselI_sub_besselI_le n a x).trans
    (mul_le_mul_of_nonneg_left hinput
      (besselSlope_nonneg n ((abs_nonneg a).trans (le_max_left _ _)))))

/-- `J_n` turns a mixed error of its argument into the absolute error
`besselSlope n (max |x| |x₀|) (r |x₀| + a)`. -/
@[roundoff_rule] theorem MixedError.besselJ {x x₀ r a : ℝ} (n : ℕ) (h : MixedError x x₀ r a) :
    MixedError (Numerics.besselJ n x) (Numerics.besselJ n x₀) 0
      (besselSlope n (max |x| |x₀|) * (r * |x₀| + a)) :=
  MixedError.of_abs_sub_le ((abs_besselJ_sub_besselJ_le n x x₀).trans
    (mul_le_mul_of_nonneg_left h.bound
      (besselSlope_nonneg n ((abs_nonneg x).trans (le_max_left _ _)))))

/-- `I_n` turns a mixed error of its argument into the absolute error
`besselSlope n (max |x| |x₀|) (r |x₀| + a)`. -/
@[roundoff_rule] theorem MixedError.besselI {x x₀ r a : ℝ} (n : ℕ) (h : MixedError x x₀ r a) :
    MixedError (Numerics.besselI n x) (Numerics.besselI n x₀) 0
      (besselSlope n (max |x| |x₀|) * (r * |x₀| + a)) :=
  MixedError.of_abs_sub_le ((abs_besselI_sub_besselI_le n x x₀).trans
    (mul_le_mul_of_nonneg_left h.bound
      (besselSlope_nonneg n ((abs_nonneg x).trans (le_max_left _ _)))))

/-- The scaled function `exp (-|x|) I_n x` amplifies the error of its argument by at most two. -/
@[roundoff_rule] theorem besselIe_error {a x result inputError localError : ℝ} (n : ℕ)
    (hinput : |a - x| ≤ inputError) (hlocal : |result - besselIe n a| ≤ localError) :
    |result - besselIe n x| ≤ 2 * inputError + localError :=
  compose_error hlocal ((abs_besselIe_sub_besselIe_le n a x).trans
    (mul_le_mul_of_nonneg_left hinput (by norm_num)))

/-- The scaled function `exp (-|x|) I_n x` turns a mixed error of its argument into the absolute
error `2 (r |x₀| + a)`. -/
@[roundoff_rule] theorem MixedError.besselIe {x x₀ r a : ℝ} (n : ℕ) (h : MixedError x x₀ r a) :
    MixedError (Numerics.besselIe n x) (Numerics.besselIe n x₀) 0 (2 * (r * |x₀| + a)) :=
  MixedError.of_abs_sub_le ((abs_besselIe_sub_besselIe_le n x x₀).trans
    (mul_le_mul_of_nonneg_left h.bound (by norm_num)))

end FloatLib.Numerics

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Numerics
open ComparisonRounding (Operand)
open LimitRounding (Rule unary)

variable {fmt : FloatFormat}

/-! ## The Bessel function `J_n` -/

/--
The rules of `J_n`: at a zero, one for the order zero and otherwise a zero, negative for `-0` and an
odd order; at an infinity a zero with that sign; and at every other finite operand the enclosures
`Enclosure.besselJ` of `J_n x`. For `|x| ≤ 1` the sign of the real result is that of `x ^ n`. From
enclosures the result is the real result rounded once where it is certified, and within the bound of
a limit rounding otherwise.
-/
def besselJRule (order : ℕ) : Operand → Rule
  | .finite negative value =>
      if value = 0 then
        if order = 0 then .rational 1 else .zero (negative && decide (order % 2 = 1))
      else .limit (Enclosure.besselJ order value) ⟨_, Enclosure.converges_besselJ order value⟩
        (if |value| ≤ 1 then some (decide (value < 0) && decide (order % 2 = 1)) else none)
  | .infinite negative => .zero (negative && decide (order % 2 = 1))

/--
`J_n` with its certificate: the value and a flag. For an IEEE descriptor and a finite argument that
is not zero, a true flag makes the value `J_n x` rounded once (`besselJ_eq_roundReal`). The rules of
the special values return `true` too.
-/
def besselJChecked (order : ℕ) (x : Model fmt) (mode : IEEERoundingMode := .nearest) :
    Model fmt × Bool :=
  unary (besselJRule order) x mode

/--
The Bessel function of the first kind `J_n x` of natural order `n`, rounded in the direction
`mode`.

For an IEEE descriptor and a finite nonzero argument, a certified result is
`Numerics.besselJ n x`, the real part of Mathlib's `Complex.besselJ`, rounded once
(`besselJ_eq_roundReal`), and a finite result to nearest is within `u |v| + 2 η` of it
(`besselJ_rounding`).
-/
def besselJ (order : ℕ) (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt :=
  (besselJChecked order x mode).1

/--
The flag of `besselJChecked`: for an IEEE descriptor and a finite argument that is not zero, `true`
makes `besselJ order x mode` `J_n x` rounded once.
-/
def besselJCertified (order : ℕ) (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Bool :=
  (besselJChecked order x mode).2

/-- At every finite operand the rule of `J_n` delivers `Numerics.besselJ n` of its value. -/
theorem besselJRule_denotes (order : ℕ) (negative : Bool) (q : ℚ) :
    (besselJRule order (.finite negative q)).Denotes (Numerics.besselJ order q) := by
  simp only [besselJRule]
  split_ifs with hq horder hsmall
  · change Numerics.besselJ order (q : ℝ) = ((1 : ℚ) : ℝ)
    rw [hq, horder, Numerics.besselJ]
    simp [Complex.besselJ_zero]
  · change Numerics.besselJ order (q : ℝ) = 0
    rw [hq, Numerics.besselJ]
    simp [Complex.besselJ_zero, horder]
  · refine ⟨Enclosure.converges_besselJ order q, fun sign hsign => ?_⟩
    rw [← Option.some.inj hsign, ← Bool.decide_and, decide_eq_decide]
    exact ⟨Enclosure.besselJ_ne_zero order hq hsmall,
      (Enclosure.besselJ_neg_iff order hsmall).symm⟩
  · exact ⟨Enclosure.converges_besselJ order q, AlgebraicRounding.signOf_none _⟩

/-- At a nonzero finite operand the rule of `J_n` delivers a positive zero for an exact zero. -/
theorem zeroSign_besselJRule (order : ℕ) (negative : Bool) {q : ℚ} (hq : q ≠ 0) :
    (besselJRule order (.finite negative q)).zeroSign = false := by
  simp only [besselJRule, hq, ↓reduceIte, Rule.zeroSign]

/--
**A certified `J_n` is correctly rounded.** For an IEEE descriptor and a finite argument with the
exact value `q ≠ 0`, a certified result is `Numerics.besselJ n q` rounded once in the direction
`mode`.
-/
theorem besselJ_eq_roundReal (hfmt : fmt.isIEEE = true) (order : ℕ) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (hne : q ≠ 0) (mode : IEEERoundingMode := .nearest)
    (hcertified : besselJCertified order x mode = true) :
    besselJ order x mode = roundReal fmt mode (Numerics.besselJ order q) := by
  have h := LimitRounding.unary_eq_roundReal hfmt hq (besselJRule_denotes order (signBit x) q)
    mode hcertified
  rw [besselJ, besselJChecked, h, zeroSign_besselJRule order _ hne]

/-- A certified `J_n` of a finite nonzero argument meets the contract `RoundsTo` of one rounding
of `Numerics.besselJ n q`, with a clear sign bit on a zero. -/
theorem besselJ_roundsTo (hfmt : fmt.isIEEE = true) (order : ℕ) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (hne : q ≠ 0) (mode : IEEERoundingMode := .nearest)
    (hcertified : besselJCertified order x mode = true) :
    RoundsTo fmt mode (Numerics.besselJ order q) (decide (Numerics.besselJ order q < 0))
      (besselJ order x mode) :=
  LimitRounding.unary_roundsTo hfmt hq (besselJRule_denotes order (signBit x) q)
    (Or.inr (zeroSign_besselJRule order _ hne)) mode hcertified

/--
**Every `J_n` within the range is finite and accurate.** For an IEEE descriptor, a finite
argument and every direction: where `J_n x` is at least half of `limitTolerance fmt` below the
largest finite number in magnitude, the result is finite and within `u |v| + 2 η` of it,
certified or not.
-/
theorem besselJ_finite_rounding (hfmt : fmt.isIEEE = true) (order : ℕ) {x : Model fmt}
    (hx : isFinite x = true)
    (hrange : |Numerics.besselJ order (toReal x)| +
      (AlgebraicRounding.limitTolerance fmt : ℝ) / 2 ≤ toReal (posMaxFinite fmt))
    (mode : IEEERoundingMode := .nearest) :
    isFinite (besselJ order x mode) = true ∧
      MixedError (toReal (besselJ order x mode)) (Numerics.besselJ order (toReal x))
        (unitRoundoffIn fmt mode) (2 * underflowErrorIn fmt mode) :=
  LimitRounding.unary_toReal_finite_rounding (F := Numerics.besselJ order) hfmt mode hx
    (fun q _ => besselJRule_denotes order (signBit x) q) hrange

/-- A finite `J_n` of a finite argument, to nearest even, is within `u |v| + 2 η` of
`v = J_n x`, with or without a certificate. -/
@[roundoff_rule] theorem besselJ_rounding (order : ℕ) (x : Model fmt)
    (hfmt : fmt.isIEEE = true) (hx : isFinite x = true)
    (hout : isFinite (besselJ order x) = true) :
    MixedError (toReal (besselJ order x)) (Numerics.besselJ order (toReal x))
      (unitRoundoffAt fmt) (2 * underflowErrorAt fmt) :=
  LimitRounding.unary_toReal_rounding (F := Numerics.besselJ order) hfmt hx
    (fun q _ => besselJRule_denotes order (signBit x) q) hout

/-- The same bound as an absolute error, for the absolute analysis of `roundoff`. -/
@[roundoff_rule] theorem abs_toReal_besselJ_sub_le (order : ℕ) (x : Model fmt)
    (hfmt : fmt.isIEEE = true) (hx : isFinite x = true)
    (hout : isFinite (besselJ order x) = true) :
    |toReal (besselJ order x) - Numerics.besselJ order (toReal x)| ≤
      unitRoundoffAt fmt * |Numerics.besselJ order (toReal x)| + 2 * underflowErrorAt fmt :=
  (besselJ_rounding order x hfmt hx hout).bound

/-- `J_n` of a finite argument is finite when an enclosure of `J_n x` stays one below the
largest finite number. -/
@[roundoff_rule] theorem isFinite_besselJ_of_mixedError (order : ℕ) (x : Model fmt)
    (hfmt : fmt.isIEEE = true) (hx : isFinite x = true) {x₀ r a : ℝ}
    (bound : MixedError (Numerics.besselJ order (toReal x)) x₀ r a)
    (range : (1 + r) * |x₀| + a + 1 ≤ toReal (posMaxFinite fmt)) :
    isFinite (besselJ order x) = true :=
  LimitRounding.isFinite_unary_of_mixedError (F := Numerics.besselJ order) hfmt hx
    (fun q _ => besselJRule_denotes order (signBit x) q) bound range

/-! ## The modified Bessel function `I_n` -/

/--
The rules of `I_n`: at a zero, one for the order zero and otherwise a zero, negative for `-0` and an
odd order; at an infinity the infinity with that sign; and at every other finite operand the
enclosures `Enclosure.besselI` of `I_n x`, a real with the sign of `x ^ n`. From enclosures the
result is the real result rounded once where it is certified, and within the bound of a limit
rounding otherwise.
-/
def besselIRule (order : ℕ) : Operand → Rule
  | .finite negative value =>
      if value = 0 then
        if order = 0 then .rational 1 else .zero (negative && decide (order % 2 = 1))
      else .limit (Enclosure.besselI order value) ⟨_, Enclosure.converges_besselI order value⟩
        (some (decide (value < 0) && decide (order % 2 = 1)))
  | .infinite negative => .infinity (negative && decide (order % 2 = 1))

/--
`I_n` with its certificate: the value and a flag. For an IEEE descriptor and a finite argument that
is not zero, a true flag makes the value `I_n x` rounded once (`besselI_eq_roundReal`). The rules of
the special values return `true` too.
-/
def besselIChecked (order : ℕ) (x : Model fmt) (mode : IEEERoundingMode := .nearest) :
    Model fmt × Bool :=
  unary (besselIRule order) x mode

/--
The modified Bessel function of the first kind `I_n x` of natural order `n`, rounded in the
direction `mode`.

For an IEEE descriptor and a finite nonzero argument, a certified result is
`Numerics.besselI n x` rounded once (`besselI_eq_roundReal`), and a finite result to nearest is
within `u |v| + 2 η` of it (`besselI_rounding`).
-/
def besselI (order : ℕ) (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt :=
  (besselIChecked order x mode).1

/--
The flag of `besselIChecked`: for an IEEE descriptor and a finite argument that is not zero, `true`
makes `besselI order x mode` `I_n x` rounded once.
-/
def besselICertified (order : ℕ) (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Bool :=
  (besselIChecked order x mode).2

/-- At every finite operand the rule of `I_n` delivers `Numerics.besselI n` of its value. -/
theorem besselIRule_denotes (order : ℕ) (negative : Bool) (q : ℚ) :
    (besselIRule order (.finite negative q)).Denotes (Numerics.besselI order q) := by
  simp only [besselIRule]
  split_ifs with hq horder
  · change Numerics.besselI order (q : ℝ) = ((1 : ℚ) : ℝ)
    rw [hq, horder, Numerics.besselI, Numerics.hypergeometric_nil_singleton]
    simp [Complex.regularizedHGFunCoeff]
  · change Numerics.besselI order (q : ℝ) = 0
    rw [hq, Numerics.besselI]
    simp [horder]
  · refine ⟨Enclosure.converges_besselI order q, fun sign hsign => ?_⟩
    rw [← Option.some.inj hsign, ← Bool.decide_and, decide_eq_decide]
    exact ⟨Enclosure.besselI_ne_zero order hq, (Enclosure.besselI_neg_iff order q).symm⟩

/-- At a nonzero finite operand the rule of `I_n` delivers a positive zero for an exact zero. -/
theorem zeroSign_besselIRule (order : ℕ) (negative : Bool) {q : ℚ} (hq : q ≠ 0) :
    (besselIRule order (.finite negative q)).zeroSign = false := by
  simp only [besselIRule, hq, ↓reduceIte, Rule.zeroSign]

/--
**A certified `I_n` is correctly rounded.** For an IEEE descriptor and a finite argument with the
exact value `q ≠ 0`, a certified result is `Numerics.besselI n q` rounded once in the direction
`mode`.
-/
theorem besselI_eq_roundReal (hfmt : fmt.isIEEE = true) (order : ℕ) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (hne : q ≠ 0) (mode : IEEERoundingMode := .nearest)
    (hcertified : besselICertified order x mode = true) :
    besselI order x mode = roundReal fmt mode (Numerics.besselI order q) := by
  have h := LimitRounding.unary_eq_roundReal hfmt hq (besselIRule_denotes order (signBit x) q)
    mode hcertified
  rw [besselI, besselIChecked, h, zeroSign_besselIRule order _ hne]

/-- A certified `I_n` of a finite nonzero argument meets the contract `RoundsTo` of one rounding
of `Numerics.besselI n q`, with the sign of `q ^ n`. -/
theorem besselI_roundsTo (hfmt : fmt.isIEEE = true) (order : ℕ) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (hne : q ≠ 0) (mode : IEEERoundingMode := .nearest)
    (hcertified : besselICertified order x mode = true) :
    RoundsTo fmt mode (Numerics.besselI order q) (decide (q < 0) && decide (order % 2 = 1))
      (besselI order x mode) := by
  have h := LimitRounding.unary_roundsTo hfmt hq (besselIRule_denotes order (signBit x) q)
    (Or.inl (Enclosure.besselI_ne_zero order hne)) mode hcertified
  have hsign : decide (Numerics.besselI order (q : ℝ) < 0) =
      (decide (q < 0) && decide (order % 2 = 1)) := by
    rw [← Bool.decide_and, decide_eq_decide]
    exact Enclosure.besselI_neg_iff order q
  rwa [hsign] at h

/--
**Every `I_n` within the range is finite and accurate.** For an IEEE descriptor, a finite
argument and every direction: where `I_n x` is at least half of `limitTolerance fmt` below the
largest finite number in magnitude, the result is finite and within `u |v| + 2 η` of it,
certified or not.
-/
theorem besselI_finite_rounding (hfmt : fmt.isIEEE = true) (order : ℕ) {x : Model fmt}
    (hx : isFinite x = true)
    (hrange : |Numerics.besselI order (toReal x)| +
      (AlgebraicRounding.limitTolerance fmt : ℝ) / 2 ≤ toReal (posMaxFinite fmt))
    (mode : IEEERoundingMode := .nearest) :
    isFinite (besselI order x mode) = true ∧
      MixedError (toReal (besselI order x mode)) (Numerics.besselI order (toReal x))
        (unitRoundoffIn fmt mode) (2 * underflowErrorIn fmt mode) :=
  LimitRounding.unary_toReal_finite_rounding (F := Numerics.besselI order) hfmt mode hx
    (fun q _ => besselIRule_denotes order (signBit x) q) hrange

/-- A finite `I_n` of a finite argument, to nearest even, is within `u |v| + 2 η` of
`v = I_n x`, with or without a certificate. -/
@[roundoff_rule] theorem besselI_rounding (order : ℕ) (x : Model fmt)
    (hfmt : fmt.isIEEE = true) (hx : isFinite x = true)
    (hout : isFinite (besselI order x) = true) :
    MixedError (toReal (besselI order x)) (Numerics.besselI order (toReal x))
      (unitRoundoffAt fmt) (2 * underflowErrorAt fmt) :=
  LimitRounding.unary_toReal_rounding (F := Numerics.besselI order) hfmt hx
    (fun q _ => besselIRule_denotes order (signBit x) q) hout

/-- The same bound as an absolute error, for the absolute analysis of `roundoff`. -/
@[roundoff_rule] theorem abs_toReal_besselI_sub_le (order : ℕ) (x : Model fmt)
    (hfmt : fmt.isIEEE = true) (hx : isFinite x = true)
    (hout : isFinite (besselI order x) = true) :
    |toReal (besselI order x) - Numerics.besselI order (toReal x)| ≤
      unitRoundoffAt fmt * |Numerics.besselI order (toReal x)| + 2 * underflowErrorAt fmt :=
  (besselI_rounding order x hfmt hx hout).bound

/-- `I_n` of a finite argument is finite when an enclosure of `I_n x` stays one below the
largest finite number. -/
@[roundoff_rule] theorem isFinite_besselI_of_mixedError (order : ℕ) (x : Model fmt)
    (hfmt : fmt.isIEEE = true) (hx : isFinite x = true) {x₀ r a : ℝ}
    (bound : MixedError (Numerics.besselI order (toReal x)) x₀ r a)
    (range : (1 + r) * |x₀| + a + 1 ≤ toReal (posMaxFinite fmt)) :
    isFinite (besselI order x) = true :=
  LimitRounding.isFinite_unary_of_mixedError (F := Numerics.besselI order) hfmt hx
    (fun q _ => besselIRule_denotes order (signBit x) q) bound range

/-! ## The scaled function `exp (-|x|) I_n x` -/

/--
The rules of the scaled function: at a zero, one for the order zero and otherwise a zero, negative
for `-0` and an odd order; at an infinity a zero with that sign; and at every other finite operand
the enclosures `Enclosure.besselIe` of `exp (-|x|) I_n x`, a real with the sign of `x ^ n`. From
enclosures the result is the real result rounded once where it is certified, and within the bound of
a limit rounding otherwise.
-/
def besselIeRule (order : ℕ) : Operand → Rule
  | .finite negative value =>
      if value = 0 then
        if order = 0 then .rational 1 else .zero (negative && decide (order % 2 = 1))
      else .limit (Enclosure.besselIe order value)
        ⟨_, Enclosure.converges_besselIe order value⟩
        (some (decide (value < 0) && decide (order % 2 = 1)))
  | .infinite negative => .zero (negative && decide (order % 2 = 1))

/--
The scaled function with its certificate: the value and a flag. For an IEEE descriptor and a finite
argument that is not zero, a true flag makes the value `exp (-|x|) I_n x` rounded once
(`besselIe_eq_roundReal`). The rules of the special values return `true` too.
-/
def besselIeChecked (order : ℕ) (x : Model fmt) (mode : IEEERoundingMode := .nearest) :
    Model fmt × Bool :=
  unary (besselIeRule order) x mode

/--
The exponentially scaled modified Bessel function `exp (-|x|) I_n x` of natural order `n`,
rounded in the direction `mode`.

For an IEEE descriptor and a finite nonzero argument, a certified result is
`Numerics.besselIe n x` rounded once (`besselIe_eq_roundReal`), and in a format whose largest
finite number is at least two every result is finite and within `u |v| + 2 η` of it
(`besselIe_finite_rounding`).
-/
def besselIe (order : ℕ) (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt :=
  (besselIeChecked order x mode).1

/--
The flag of `besselIeChecked`: for an IEEE descriptor and a finite argument that is not zero, `true`
makes `besselIe order x mode` `exp (-|x|) I_n x` rounded once.
-/
def besselIeCertified (order : ℕ) (x : Model fmt) (mode : IEEERoundingMode := .nearest) :
    Bool :=
  (besselIeChecked order x mode).2

/-- At every finite operand the rule of the scaled function delivers `Numerics.besselIe n` of
its value. -/
theorem besselIeRule_denotes (order : ℕ) (negative : Bool) (q : ℚ) :
    (besselIeRule order (.finite negative q)).Denotes (Numerics.besselIe order q) := by
  simp only [besselIeRule]
  split_ifs with hq horder
  · change Numerics.besselIe order (q : ℝ) = ((1 : ℚ) : ℝ)
    rw [hq, horder, Rat.cast_zero, Numerics.besselIe_zero]
    simp
  · change Numerics.besselIe order (q : ℝ) = 0
    rw [hq, Rat.cast_zero, Numerics.besselIe_zero]
    simp [horder]
  · refine ⟨Enclosure.converges_besselIe order q, fun sign hsign => ?_⟩
    rw [← Option.some.inj hsign, ← Bool.decide_and, decide_eq_decide]
    exact ⟨Enclosure.besselIe_ne_zero order hq, (Enclosure.besselIe_neg_iff order q).symm⟩

/-- At a nonzero finite operand the rule of the scaled function delivers a positive zero for an
exact zero. -/
theorem zeroSign_besselIeRule (order : ℕ) (negative : Bool) {q : ℚ} (hq : q ≠ 0) :
    (besselIeRule order (.finite negative q)).zeroSign = false := by
  simp only [besselIeRule, hq, ↓reduceIte, Rule.zeroSign]

/--
**A certified `besselIe` is correctly rounded.** For an IEEE descriptor and a finite argument
with the exact value `q ≠ 0`, a certified result is `Numerics.besselIe n q` rounded once in the
direction `mode`.
-/
theorem besselIe_eq_roundReal (hfmt : fmt.isIEEE = true) (order : ℕ) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (hne : q ≠ 0) (mode : IEEERoundingMode := .nearest)
    (hcertified : besselIeCertified order x mode = true) :
    besselIe order x mode = roundReal fmt mode (Numerics.besselIe order q) := by
  have h := LimitRounding.unary_eq_roundReal hfmt hq (besselIeRule_denotes order (signBit x) q)
    mode hcertified
  rw [besselIe, besselIeChecked, h, zeroSign_besselIeRule order _ hne]

/-- A certified `besselIe` of a finite nonzero argument meets the contract `RoundsTo` of one
rounding of `Numerics.besselIe n q`, with the sign of `q ^ n`. -/
theorem besselIe_roundsTo (hfmt : fmt.isIEEE = true) (order : ℕ) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (hne : q ≠ 0) (mode : IEEERoundingMode := .nearest)
    (hcertified : besselIeCertified order x mode = true) :
    RoundsTo fmt mode (Numerics.besselIe order q) (decide (q < 0) && decide (order % 2 = 1))
      (besselIe order x mode) := by
  have h := LimitRounding.unary_roundsTo hfmt hq (besselIeRule_denotes order (signBit x) q)
    (Or.inl (Enclosure.besselIe_ne_zero order hne)) mode hcertified
  have hsign : decide (Numerics.besselIe order (q : ℝ) < 0) =
      (decide (q < 0) && decide (order % 2 = 1)) := by
    rw [← Bool.decide_and, decide_eq_decide]
    exact Enclosure.besselIe_neg_iff order q
  rwa [hsign] at h

/--
**Every `besselIe` of a finite argument is finite and accurate.** For an IEEE descriptor whose
largest finite number is at least two, a finite argument and every direction, the result is
finite and within `u |v| + 2 η` of `v = exp (-|x|) I_n x`, certified or not: the real function
stays within one in magnitude.
-/
theorem besselIe_finite_rounding (hfmt : fmt.isIEEE = true) (order : ℕ) {x : Model fmt}
    (hx : isFinite x = true) (hrange : 2 ≤ toReal (posMaxFinite fmt))
    (mode : IEEERoundingMode := .nearest) :
    isFinite (besselIe order x mode) = true ∧
      MixedError (toReal (besselIe order x mode)) (Numerics.besselIe order (toReal x))
        (unitRoundoffIn fmt mode) (2 * underflowErrorIn fmt mode) := by
  have hvalue := Numerics.abs_besselIe_le_one order (toReal x)
  have htolerance := AlgebraicRounding.limitTolerance_le_one fmt
  exact LimitRounding.unary_toReal_finite_rounding (F := Numerics.besselIe order) hfmt mode hx
    (fun q _ => besselIeRule_denotes order (signBit x) q) (by linarith)

/-- `besselIe` of a finite argument, to nearest even, is within `u |v| + 2 η` of
`v = exp (-|x|) I_n x` in a format whose largest finite number is at least two, with or without
a certificate. -/
@[roundoff_rule] theorem besselIe_rounding (order : ℕ) (x : Model fmt)
    (hfmt : fmt.isIEEE = true) (hx : isFinite x = true)
    (hrange : 2 ≤ toReal (posMaxFinite fmt)) :
    MixedError (toReal (besselIe order x)) (Numerics.besselIe order (toReal x))
      (unitRoundoffAt fmt) (2 * underflowErrorAt fmt) := by
  simpa using (besselIe_finite_rounding hfmt order hx hrange .nearest).2

/-- The same bound as an absolute error, for the absolute analysis of `roundoff`. -/
@[roundoff_rule] theorem abs_toReal_besselIe_sub_le (order : ℕ) (x : Model fmt)
    (hfmt : fmt.isIEEE = true) (hx : isFinite x = true)
    (hrange : 2 ≤ toReal (posMaxFinite fmt)) :
    |toReal (besselIe order x) - Numerics.besselIe order (toReal x)| ≤
      unitRoundoffAt fmt * |Numerics.besselIe order (toReal x)| + 2 * underflowErrorAt fmt :=
  (besselIe_rounding order x hfmt hx hrange).bound

/-- `besselIe` of a finite argument is finite in a format whose largest finite number is at
least two. -/
@[roundoff_rule] theorem isFinite_besselIe (order : ℕ) (x : Model fmt)
    (hfmt : fmt.isIEEE = true) (hx : isFinite x = true)
    (hrange : 2 ≤ toReal (posMaxFinite fmt)) : isFinite (besselIe order x) = true :=
  (besselIe_finite_rounding hfmt order hx hrange .nearest).1

end Model
end FloatLib.Floats.Formats.BinaryInterchange
