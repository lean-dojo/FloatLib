/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLib.Tactic.Roundoff.Extension -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Limit.Proof
public import FloatLib.Numerics.Enclosure.Special.Digamma
public import FloatLib.Numerics.Enclosure.Special.Gamma
public import FloatLib.Numerics.ErrorBound.Algebra
public import FloatLib.Numerics.MixedError.Basic
public import FloatLib.Tactic.Roundoff.Extension

/-!
# The logarithm of the gamma function and the digamma function

`Model.lgamma x mode` is `Numerics.lgamma x = log |Γ x|`, Mathlib's `Real.log (Real.Gamma x)`,
for every binary `FloatFormat` and every rounding direction. It is a function of
`LimitRounding`: the real result is known by the convergent enclosures `Enclosure.lgamma`, and
it is rounded once when an enclosure decides the rounding.

For an IEEE descriptor and a finite argument that is not zero or a negative integer:

* `lgamma_eq_roundReal`: a certified result (`lgammaCertified`) is the real result rounded once
  in the direction `mode`. `lgamma_roundsTo` states it as the contract `RoundsTo`.
* `lgamma_finite_rounding`: where the real result is at least half of `limitTolerance fmt` below
  the largest finite number in magnitude, the result is finite and within `u |v| + 2 η` of it,
  in every direction, certified or not.
* `lgamma_rounding`, `abs_toReal_lgamma_sub_le`: a finite result to nearest even is within
  `u |v| + 2 η`, as rules that `roundoff` reads in its mixed and its absolute analysis.
  `isFinite_lgamma_of_mixedError` gives the finiteness from an enclosure of the real result that
  stays one below the largest finite number. `lgamma_error` and `MixedError.lgamma` propagate the
  error of a computed positive argument: between two positive arguments `log Γ` changes by at
  most `2 / min + max` times their distance.

Special values (C23 F.10.8.3): `lgamma 1 = lgamma 2 = +0`, `lgamma (±∞) = +∞`, the result at
zero and at a negative integer is `+∞`, and a NaN gives that NaN quieted. A format without
infinities gives `nativeOverflow` in the place of `+∞`: its NaN, or its largest finite value when
it has neither. The divide-by-zero flag of a pole is not modelled.

The evaluation carries the argument into `[1, 2)` by the recurrence of the gamma function, which
takes about `|x|` multiplications of rationals. It is meant for arguments of moderate size, and
the theorems hold at every finite argument.

`Model.digamma x mode` is the digamma function `ψ`, the real part of Mathlib's
`Complex.digamma`, in the same way, with the enclosures `Enclosure.digamma` from the
Euler–Maclaurin formula. It has the same six kinds of statements: `digamma_eq_roundReal`,
`digamma_roundsTo`, `digamma_finite_rounding`, the `roundoff` rules `digamma_rounding`,
`abs_toReal_digamma_sub_le` and `isFinite_digamma_of_mixedError`, and the propagation rules
`digamma_error` and `MixedError.digamma` for positive arguments, where `ψ` changes by at most
`1 / m ^ 2 + 1 / m` times the distance for the smaller argument `m`. Its special values:
`ψ (+0) = -∞`, `ψ (-0) = +∞`, the invalid result at a negative integer and at `-∞`, and
`ψ (+∞) = +∞`. A large positive argument needs no step of the recurrence.
-/

@[expose] public section

namespace FloatLib.Numerics

/-- The logarithm of the gamma function at positive arguments amplifies the error of its argument
by at most `2 / min a x + max a x`. -/
@[roundoff_rule] theorem lgamma_error {a x result inputError localError : ℝ} (ha : 0 < a)
    (hx : 0 < x) (hinput : |a - x| ≤ inputError) (hlocal : |result - lgamma a| ≤ localError) :
    |result - lgamma x| ≤ (2 / min a x + max a x) * inputError + localError :=
  compose_error hlocal ((abs_lgamma_sub_lgamma_le ha hx).trans
    (mul_le_mul_of_nonneg_left hinput (by positivity)))

/-- The logarithm of the gamma function turns a mixed error of a positive argument into the
absolute error `(2 / min x x₀ + max x x₀) (r |x₀| + a)`. -/
@[roundoff_rule] theorem MixedError.lgamma {x x₀ r a : ℝ} (h : MixedError x x₀ r a) (hx : 0 < x)
    (hx₀ : 0 < x₀) :
    MixedError (Numerics.lgamma x) (Numerics.lgamma x₀) 0
      ((2 / min x x₀ + max x x₀) * (r * |x₀| + a)) :=
  MixedError.of_abs_sub_le ((abs_lgamma_sub_lgamma_le hx hx₀).trans
    (mul_le_mul_of_nonneg_left h.bound (by positivity)))

/-- The digamma function at positive arguments amplifies the error of its argument by at most
`1 / m ^ 2 + 1 / m`, for the smaller `m` of the computed and the exact argument. -/
@[roundoff_rule] theorem digamma_error {a x result inputError localError : ℝ} (ha : 0 < a)
    (hx : 0 < x) (hinput : |a - x| ≤ inputError) (hlocal : |result - digamma a| ≤ localError) :
    |result - digamma x| ≤ (1 / min a x ^ 2 + 1 / min a x) * inputError + localError :=
  compose_error hlocal ((abs_digamma_sub_digamma_le ha hx).trans
    (mul_le_mul_of_nonneg_left hinput (by positivity)))

/-- The digamma function turns a mixed error of a positive argument into the absolute error
`(1 / m ^ 2 + 1 / m) (r |x₀| + a)`, for the smaller `m` of the two arguments. -/
@[roundoff_rule] theorem MixedError.digamma {x x₀ r a : ℝ} (h : MixedError x x₀ r a)
    (hx : 0 < x) (hx₀ : 0 < x₀) :
    MixedError (Numerics.digamma x) (Numerics.digamma x₀) 0
      ((1 / min x x₀ ^ 2 + 1 / min x x₀) * (r * |x₀| + a)) :=
  MixedError.of_abs_sub_le ((abs_digamma_sub_digamma_le hx hx₀).trans
    (mul_le_mul_of_nonneg_left h.bound (by positivity)))

end FloatLib.Numerics

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Numerics
open ComparisonRounding (Operand)
open LimitRounding (Rule unary)

variable {fmt : FloatFormat}

/-- A rational that is not at most zero with the denominator one is not zero or a negative
integer. -/
theorem ne_neg_natCast_of_not_pole {q : ℚ} (h : ¬(q ≤ 0 ∧ q.den = 1)) (m : ℕ) :
    q ≠ -(m : ℚ) := by
  intro hq
  apply h
  subst hq
  exact ⟨by simp, by simp⟩

/-- A rational that is not zero or a negative integer is not at most zero with the denominator
one. -/
theorem not_pole_of_ne_neg_natCast {q : ℚ} (h : ∀ m : ℕ, q ≠ -(m : ℚ)) :
    ¬(q ≤ 0 ∧ q.den = 1) := by
  rintro ⟨hle, hden⟩
  have hint : (q.num : ℚ) = q := Rat.intCast_num_of_den_eq_one hden
  have hnum : q.num ≤ 0 := Rat.num_nonpos.mpr hle
  have habs : ((q.num.natAbs : ℕ) : ℚ) = -(q.num : ℚ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonpos (by exact_mod_cast hnum)]
  refine h q.num.natAbs ?_
  rw [habs, _root_.neg_neg]
  exact hint.symm

/--
The rules of `lgamma` (C23 F.10.8.3): `+∞` (`nativeOverflow` in a format without infinities) at
zero, at a negative integer and at both infinities,
`+0` at one and at two, and at every other finite operand the enclosures `Enclosure.lgamma` of
`log |Γ x|`. From enclosures the result is the real result rounded once where it is certified, and
within the bound of a limit rounding otherwise.
-/
def lgammaRule : Operand → Rule
  | .finite _ value =>
      if hpole : value ≤ 0 ∧ value.den = 1 then .infinity false
      else if value = 1 ∨ value = 2 then .zero false
      else .limit (Enclosure.lgamma value)
        ⟨_, Enclosure.converges_lgamma (ne_neg_natCast_of_not_pole hpole)⟩ none
  | .infinite _ => .infinity false

/--
`lgamma` with its certificate: the value and a flag. For an IEEE descriptor and a finite argument
that is not zero or a negative integer, a true flag makes the value `log |Γ x|` rounded once
(`lgamma_eq_roundReal`). The rules of the special values return `true` too.
-/
def lgammaChecked (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt × Bool :=
  unary lgammaRule x mode

/--
The logarithm of the gamma function `log |Γ x|`, rounded in the direction `mode`.

For an IEEE descriptor and a finite argument that is not zero or a negative integer, a certified
result is `Numerics.lgamma x` rounded once (`lgamma_eq_roundReal`), and a finite result to
nearest is within `u |v| + 2 η` of it (`lgamma_rounding`). The result is `+0` at one and at two,
`+∞` (`nativeOverflow` in a format without infinities) at zero, at a negative integer and at both
infinities, and a NaN gives that NaN quieted.
-/
def lgamma (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt :=
  (lgammaChecked x mode).1

/--
The flag of `lgammaChecked`: for an IEEE descriptor and a finite argument that is not zero or a
negative integer, `true` makes `lgamma x mode` `log |Γ x|` rounded once.
-/
def lgammaCertified (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Bool :=
  (lgammaChecked x mode).2

/-- At every finite operand that is not zero or a negative integer, the rule of `lgamma`
delivers `Numerics.lgamma q`. -/
theorem lgammaRule_denotes (negative : Bool) {q : ℚ} (hq : ∀ m : ℕ, q ≠ -(m : ℚ)) :
    (lgammaRule (.finite negative q)).Denotes (Numerics.lgamma q) := by
  simp only [lgammaRule, not_pole_of_ne_neg_natCast hq, ↓reduceDIte]
  split_ifs with hexact
  · change Numerics.lgamma (q : ℝ) = 0
    rcases hexact with rfl | rfl
    · rw [Rat.cast_one, Numerics.lgamma_one]
    · rw [Rat.cast_ofNat, Numerics.lgamma_two]
  · exact ⟨Enclosure.converges_lgamma hq, AlgebraicRounding.signOf_none _⟩

/-- The rule of `lgamma` at a finite operand delivers a positive zero for an exact zero. -/
theorem zeroSign_lgammaRule (negative : Bool) (q : ℚ) :
    (lgammaRule (.finite negative q)).zeroSign = false := by
  simp only [lgammaRule]
  split_ifs <;> rfl

/--
**A certified `lgamma` is correctly rounded.** For an IEEE descriptor and a finite argument with
the exact value `q` that is not zero or a negative integer, a certified result is
`Numerics.lgamma q` rounded once in the direction `mode`.
-/
theorem lgamma_eq_roundReal (hfmt : fmt.isIEEE = true) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (hpole : ∀ m : ℕ, q ≠ -(m : ℚ))
    (mode : IEEERoundingMode := .nearest) (hcertified : lgammaCertified x mode = true) :
    lgamma x mode = roundReal fmt mode (Numerics.lgamma q) := by
  have h := LimitRounding.unary_eq_roundReal hfmt hq (lgammaRule_denotes (signBit x) hpole) mode
    hcertified
  rw [lgamma, lgammaChecked, h, zeroSign_lgammaRule]

/-- A certified `lgamma` of a finite argument that is not zero or a negative integer meets the
contract `RoundsTo` of one rounding of `log |Γ q|`, with a clear sign bit on a zero. -/
theorem lgamma_roundsTo (hfmt : fmt.isIEEE = true) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (hpole : ∀ m : ℕ, q ≠ -(m : ℚ))
    (mode : IEEERoundingMode := .nearest) (hcertified : lgammaCertified x mode = true) :
    RoundsTo fmt mode (Numerics.lgamma q) (decide (Numerics.lgamma q < 0))
      (lgamma x mode) :=
  LimitRounding.unary_roundsTo hfmt hq (lgammaRule_denotes (signBit x) hpole)
    (Or.inr (zeroSign_lgammaRule _ q)) mode hcertified

/-- The exact value of a finite argument that is not zero or a negative integer, as a real, is
not one as a rational. -/
theorem ne_neg_natCast_of_toReal {x : Model fmt} {q : ℚ} (hq : toRat? x = some q)
    (hpole : ∀ m : ℕ, toReal x ≠ -(m : ℝ)) (m : ℕ) : q ≠ -(m : ℚ) := by
  intro h
  apply hpole m
  rw [Algebraic.toReal_of_toRat?_eq_some hq, h]
  push_cast
  rfl

/--
**Every `lgamma` within the range is finite and accurate.** For an IEEE descriptor, a finite
argument that is not zero or a negative integer, and every direction: where `log |Γ x|` is at
least half of `limitTolerance fmt` below the largest finite number in magnitude, the result is
finite and within `u |v| + 2 η` of it, certified or not.
-/
theorem lgamma_finite_rounding (hfmt : fmt.isIEEE = true) {x : Model fmt}
    (hx : isFinite x = true) (hpole : ∀ m : ℕ, toReal x ≠ -(m : ℝ))
    (hrange : |Numerics.lgamma (toReal x)| +
      (AlgebraicRounding.limitTolerance fmt : ℝ) / 2 ≤ toReal (posMaxFinite fmt))
    (mode : IEEERoundingMode := .nearest) :
    isFinite (lgamma x mode) = true ∧
      MixedError (toReal (lgamma x mode)) (Numerics.lgamma (toReal x))
        (unitRoundoffIn fmt mode) (2 * underflowErrorIn fmt mode) :=
  LimitRounding.unary_toReal_finite_rounding (F := Numerics.lgamma) hfmt mode hx
    (fun _ hq => lgammaRule_denotes (signBit x) (ne_neg_natCast_of_toReal hq hpole)) hrange

/-- A finite `lgamma` of a finite argument that is not zero or a negative integer, to nearest
even, is within `u |v| + 2 η` of `v = log |Γ x|`, with or without a certificate. -/
@[roundoff_rule] theorem lgamma_rounding (x : Model fmt) (hfmt : fmt.isIEEE = true)
    (hx : isFinite x = true) (hpole : ∀ m : ℕ, toReal x ≠ -(m : ℝ))
    (hout : isFinite (lgamma x) = true) :
    MixedError (toReal (lgamma x)) (Numerics.lgamma (toReal x)) (unitRoundoffAt fmt)
      (2 * underflowErrorAt fmt) :=
  LimitRounding.unary_toReal_rounding (F := Numerics.lgamma) hfmt hx
    (fun _ hq => lgammaRule_denotes (signBit x) (ne_neg_natCast_of_toReal hq hpole)) hout

/-- The same bound as an absolute error, for the absolute analysis of `roundoff`. -/
@[roundoff_rule] theorem abs_toReal_lgamma_sub_le (x : Model fmt) (hfmt : fmt.isIEEE = true)
    (hx : isFinite x = true) (hpole : ∀ m : ℕ, toReal x ≠ -(m : ℝ))
    (hout : isFinite (lgamma x) = true) :
    |toReal (lgamma x) - Numerics.lgamma (toReal x)| ≤
      unitRoundoffAt fmt * |Numerics.lgamma (toReal x)| + 2 * underflowErrorAt fmt :=
  (lgamma_rounding x hfmt hx hpole hout).bound

/-- `lgamma` of a finite argument that is not zero or a negative integer is finite when an
enclosure of `log |Γ x|` stays one below the largest finite number. -/
@[roundoff_rule] theorem isFinite_lgamma_of_mixedError (x : Model fmt) (hfmt : fmt.isIEEE = true)
    (hx : isFinite x = true) (hpole : ∀ m : ℕ, toReal x ≠ -(m : ℝ)) {x₀ r a : ℝ}
    (bound : MixedError (Numerics.lgamma (toReal x)) x₀ r a)
    (range : (1 + r) * |x₀| + a + 1 ≤ toReal (posMaxFinite fmt)) :
    isFinite (lgamma x) = true :=
  LimitRounding.isFinite_unary_of_mixedError (F := Numerics.lgamma) hfmt hx
    (fun _ hq => lgammaRule_denotes (signBit x) (ne_neg_natCast_of_toReal hq hpole)) bound range

/-! ## The digamma function -/

/--
The rules of the digamma function: at a zero the infinity of the opposite sign, the invalid result
at a negative integer and at `-∞`, `+∞` at `+∞`, and at every other finite operand the enclosures
`Enclosure.digamma` of `ψ x`. From enclosures the result is the real result rounded once where it is
certified, and within the bound of a limit rounding otherwise.
-/
def digammaRule : Operand → Rule
  | .finite negative value =>
      if value = 0 then .infinity (!negative)
      else if hpole : value ≤ 0 ∧ value.den = 1 then .invalid
      else .limit (Enclosure.digamma value)
        ⟨_, Enclosure.converges_digamma (ne_neg_natCast_of_not_pole hpole)⟩ none
  | .infinite negative => if negative then .invalid else .infinity false

/--
The digamma function with its certificate: the value and a flag. For an IEEE descriptor and a finite
argument that is not zero or a negative integer, a true flag makes the value `ψ x` rounded once
(`digamma_eq_roundReal`). The rules of the special values return `true` too.
-/
def digammaChecked (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt × Bool :=
  unary digammaRule x mode

/--
The digamma function `ψ x`, the logarithmic derivative of the gamma function, rounded in the
direction `mode`.

For an IEEE descriptor and a finite argument that is not zero or a negative integer, a certified
result is `Numerics.digamma x`, the real part of Mathlib's `Complex.digamma`, rounded once
(`digamma_eq_roundReal`), and a finite result to nearest is within `u |v| + 2 η` of it
(`digamma_rounding`).
-/
def digamma (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt :=
  (digammaChecked x mode).1

/--
The flag of `digammaChecked`: for an IEEE descriptor and a finite argument that is not zero or a
negative integer, `true` makes `digamma x mode` `ψ x` rounded once.
-/
def digammaCertified (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Bool :=
  (digammaChecked x mode).2

/-- At every finite operand that is not zero or a negative integer, the rule of the digamma
function delivers `Numerics.digamma q`. -/
theorem digammaRule_denotes (negative : Bool) {q : ℚ} (hq : ∀ m : ℕ, q ≠ -(m : ℚ)) :
    (digammaRule (.finite negative q)).Denotes (Numerics.digamma q) := by
  have hzero : q ≠ 0 := fun h => hq 0 (by simpa using h)
  simp only [digammaRule, hzero, not_pole_of_ne_neg_natCast hq, ↓reduceIte, ↓reduceDIte]
  exact ⟨Enclosure.converges_digamma hq, AlgebraicRounding.signOf_none _⟩

/-- The rule of the digamma function at a finite operand that is not zero or a negative integer
delivers a positive zero for an exact zero. -/
theorem zeroSign_digammaRule (negative : Bool) {q : ℚ} (hq : ∀ m : ℕ, q ≠ -(m : ℚ)) :
    (digammaRule (.finite negative q)).zeroSign = false := by
  have hzero : q ≠ 0 := fun h => hq 0 (by simpa using h)
  simp only [digammaRule, hzero, not_pole_of_ne_neg_natCast hq, ↓reduceIte, ↓reduceDIte,
    Rule.zeroSign]

/--
**A certified `digamma` is correctly rounded.** For an IEEE descriptor and a finite argument with
the exact value `q` that is not zero or a negative integer, a certified result is
`Numerics.digamma q` rounded once in the direction `mode`.
-/
theorem digamma_eq_roundReal (hfmt : fmt.isIEEE = true) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (hpole : ∀ m : ℕ, q ≠ -(m : ℚ))
    (mode : IEEERoundingMode := .nearest) (hcertified : digammaCertified x mode = true) :
    digamma x mode = roundReal fmt mode (Numerics.digamma q) := by
  have h := LimitRounding.unary_eq_roundReal hfmt hq (digammaRule_denotes (signBit x) hpole) mode
    hcertified
  rw [digamma, digammaChecked, h, zeroSign_digammaRule _ hpole]

/-- A certified `digamma` of a finite argument that is not zero or a negative integer meets the
contract `RoundsTo` of one rounding of `ψ q`, with a clear sign bit on a zero. -/
theorem digamma_roundsTo (hfmt : fmt.isIEEE = true) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (hpole : ∀ m : ℕ, q ≠ -(m : ℚ))
    (mode : IEEERoundingMode := .nearest) (hcertified : digammaCertified x mode = true) :
    RoundsTo fmt mode (Numerics.digamma q) (decide (Numerics.digamma q < 0))
      (digamma x mode) :=
  LimitRounding.unary_roundsTo hfmt hq (digammaRule_denotes (signBit x) hpole)
    (Or.inr (zeroSign_digammaRule _ hpole)) mode hcertified

/--
**Every `digamma` within the range is finite and accurate.** For an IEEE descriptor, a finite
argument that is not zero or a negative integer, and every direction: where `ψ x` is at least
half of `limitTolerance fmt` below the largest finite number in magnitude, the result is finite
and within `u |v| + 2 η` of it, certified or not.
-/
theorem digamma_finite_rounding (hfmt : fmt.isIEEE = true) {x : Model fmt}
    (hx : isFinite x = true) (hpole : ∀ m : ℕ, toReal x ≠ -(m : ℝ))
    (hrange : |Numerics.digamma (toReal x)| +
      (AlgebraicRounding.limitTolerance fmt : ℝ) / 2 ≤ toReal (posMaxFinite fmt))
    (mode : IEEERoundingMode := .nearest) :
    isFinite (digamma x mode) = true ∧
      MixedError (toReal (digamma x mode)) (Numerics.digamma (toReal x))
        (unitRoundoffIn fmt mode) (2 * underflowErrorIn fmt mode) :=
  LimitRounding.unary_toReal_finite_rounding (F := Numerics.digamma) hfmt mode hx
    (fun _ hq => digammaRule_denotes (signBit x) (ne_neg_natCast_of_toReal hq hpole)) hrange

/-- A finite `digamma` of a finite argument that is not zero or a negative integer, to nearest
even, is within `u |v| + 2 η` of `v = ψ x`, with or without a certificate. -/
@[roundoff_rule] theorem digamma_rounding (x : Model fmt) (hfmt : fmt.isIEEE = true)
    (hx : isFinite x = true) (hpole : ∀ m : ℕ, toReal x ≠ -(m : ℝ))
    (hout : isFinite (digamma x) = true) :
    MixedError (toReal (digamma x)) (Numerics.digamma (toReal x)) (unitRoundoffAt fmt)
      (2 * underflowErrorAt fmt) :=
  LimitRounding.unary_toReal_rounding (F := Numerics.digamma) hfmt hx
    (fun _ hq => digammaRule_denotes (signBit x) (ne_neg_natCast_of_toReal hq hpole)) hout

/-- The same bound as an absolute error, for the absolute analysis of `roundoff`. -/
@[roundoff_rule] theorem abs_toReal_digamma_sub_le (x : Model fmt) (hfmt : fmt.isIEEE = true)
    (hx : isFinite x = true) (hpole : ∀ m : ℕ, toReal x ≠ -(m : ℝ))
    (hout : isFinite (digamma x) = true) :
    |toReal (digamma x) - Numerics.digamma (toReal x)| ≤
      unitRoundoffAt fmt * |Numerics.digamma (toReal x)| + 2 * underflowErrorAt fmt :=
  (digamma_rounding x hfmt hx hpole hout).bound

/-- `digamma` of a finite argument that is not zero or a negative integer is finite when an
enclosure of `ψ x` stays one below the largest finite number. -/
@[roundoff_rule] theorem isFinite_digamma_of_mixedError (x : Model fmt)
    (hfmt : fmt.isIEEE = true) (hx : isFinite x = true)
    (hpole : ∀ m : ℕ, toReal x ≠ -(m : ℝ)) {x₀ r a : ℝ}
    (bound : MixedError (Numerics.digamma (toReal x)) x₀ r a)
    (range : (1 + r) * |x₀| + a + 1 ≤ toReal (posMaxFinite fmt)) :
    isFinite (digamma x) = true :=
  LimitRounding.isFinite_unary_of_mixedError (F := Numerics.digamma) hfmt hx
    (fun _ hq => digammaRule_denotes (signBit x) (ne_neg_natCast_of_toReal hq hpole)) bound range

end Model
end FloatLib.Floats.Formats.BinaryInterchange
