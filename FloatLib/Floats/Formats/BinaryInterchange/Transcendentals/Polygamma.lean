/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Gamma
public import FloatLib.Numerics.Enclosure.Special.Polygamma

/-!
# The polygamma functions

`Model.polygamma n x mode` is the polygamma function `Numerics.polygamma n x = ψ⁽ⁿ⁾ x` for every
natural order `n`, every binary `FloatFormat` and every rounding direction: `Model.digamma` for
`n = 0`, and for `n ≥ 1` a function of `LimitRounding` whose real result is known by the
convergent enclosures `Enclosure.polygamma`, from the Hurwitz zeta function at the integer
`n + 1`.

For an IEEE descriptor and a finite argument that is not zero or a negative integer:

* `polygamma_eq_roundReal`: a certified result (`polygammaCertified`) is `ψ⁽ⁿ⁾ x` rounded once in
  the direction `mode`. `polygamma_roundsTo` states it as the contract `RoundsTo`.
* `polygamma_finite_rounding`: where `|ψ⁽ⁿ⁾ x|` is at least half of `limitTolerance fmt` below the
  largest finite number, the result is finite and within `u |v| + 2 η` of it, in every
  direction, certified or not.
* `polygamma_rounding`, `abs_toReal_polygamma_sub_le`: a finite result to nearest even is within
  `u |v| + 2 η`, as rules that `roundoff` reads in its mixed and its absolute analysis.
  `isFinite_polygamma_of_mixedError` gives the finiteness from an enclosure of the real result
  that stays one below the largest finite number. `polygamma_error` and `MixedError.polygamma`
  propagate the error of a computed positive argument, where `ψ⁽ⁿ⁾` changes by at most
  `(n + 1)! (1 / m ^ (n + 2) + 1 / ((n + 1) m ^ (n + 1)))` times the distance for the smaller
  argument `m`.

The enclosures are those of `ζ (n + 1, ·)`, with one more term for each unit between a negative
argument and zero, and their rationals are as long as the argument. So a call takes seconds, half
a minute for `polygamma 2` at `2 ^ 100`, and minutes at a high order or far below zero: about
five seconds for a binary64 `polygamma 20 2.5`, three and a half minutes for `polygamma 40 2.5`,
and over a minute for `polygamma 1` at `-(2^18 + 1/2)`.

Special values for `n ≥ 1`: at a zero and at a negative integer the result is `+∞` for an odd
`n`, where the function tends to `+∞` on both sides. For an even `n` it is `-∞` at `+0`, `+∞` at
`-0`, and the default NaN at a negative integer. `ψ⁽ⁿ⁾ (+∞)` is `+0` for an odd `n` and `-0` for
an even one, and `ψ⁽ⁿ⁾ (-∞)` is the default NaN. The divide-by-zero flag of a pole is not
modelled.
-/

@[expose] public section

open scoped Nat

namespace FloatLib.Numerics

/-- `ψ⁽ⁿ⁾` at positive arguments amplifies the error of its argument by at most
`(n + 1)! (1 / m ^ (n + 2) + 1 / ((n + 1) m ^ (n + 1)))`, for the smaller `m` of the computed and
the exact argument. -/
@[roundoff_rule] theorem polygamma_error {a x result inputError localError : ℝ} (n : ℕ)
    (ha : 0 < a) (hx : 0 < x) (hinput : |a - x| ≤ inputError)
    (hlocal : |result - polygamma n a| ≤ localError) :
    |result - polygamma n x| ≤
      ((n + 1)! : ℝ) * (1 / min a x ^ (n + 2) + 1 / (((n : ℝ) + 1) * min a x ^ (n + 1))) *
        inputError + localError :=
  compose_error hlocal ((abs_polygamma_sub_polygamma_le n ha hx).trans
    (mul_le_mul_of_nonneg_left hinput (by positivity)))

/-- `ψ⁽ⁿ⁾` turns a mixed error of a positive argument into the absolute error
`(n + 1)! (1 / m ^ (n + 2) + 1 / ((n + 1) m ^ (n + 1))) (r |x₀| + a)`, for the smaller `m` of the
two arguments. -/
@[roundoff_rule] theorem MixedError.polygamma {x x₀ r a : ℝ} (n : ℕ) (h : MixedError x x₀ r a)
    (hx : 0 < x) (hx₀ : 0 < x₀) :
    MixedError (Numerics.polygamma n x) (Numerics.polygamma n x₀) 0
      (((n + 1)! : ℝ) * (1 / min x x₀ ^ (n + 2) + 1 / (((n : ℝ) + 1) * min x x₀ ^ (n + 1))) *
        (r * |x₀| + a)) :=
  MixedError.of_abs_sub_le ((abs_polygamma_sub_polygamma_le n hx hx₀).trans
    (mul_le_mul_of_nonneg_left h.bound (by positivity)))

end FloatLib.Numerics

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Numerics
open ComparisonRounding (Operand)
open LimitRounding (Rule unary)

variable {fmt : FloatFormat}

/--
The rules of `ψ⁽ⁿ⁾`: those of the digamma function for `n = 0`. For `n ≥ 1`: at a zero `+∞` for an
odd `n` and the infinity of the opposite sign for an even one, at a negative integer `+∞` for an odd
`n` and the invalid result for an even one, at `+∞` a zero that is negative for an even `n`, the
invalid result at `-∞`, and at every other finite operand the enclosures `Enclosure.polygamma` of
`ψ⁽ⁿ⁾ x`, with its sign at a positive operand. From enclosures the result is the real result rounded
once where it is certified, and within the bound of a limit rounding otherwise.
-/
def polygammaRule (order : ℕ) : Operand → Rule :=
  if horder : order = 0 then digammaRule
  else fun operand =>
    match operand with
    | .finite negative value =>
        if value = 0 then .infinity (decide (Even order) && !negative)
        else if value ≤ 0 ∧ value.den = 1 then
          if Even order then .invalid else .infinity false
        else
          .limit (Enclosure.polygamma order value)
            ⟨_, Enclosure.converges_polygamma horder value⟩
            (if 0 < value then some (decide (Even order)) else none)
    | .infinite negative => if negative then .invalid else .zero (decide (Even order))

/--
`ψ⁽ⁿ⁾ x` with its certificate: the value and a flag. For an IEEE descriptor and a finite argument
that is not zero or a negative integer, a true flag makes the value `ψ⁽ⁿ⁾ x` rounded once
(`polygamma_eq_roundReal`). The rules of the special values return `true` too.
-/
def polygammaChecked (order : ℕ) (x : Model fmt) (mode : IEEERoundingMode := .nearest) :
    Model fmt × Bool :=
  unary (polygammaRule order) x mode

/--
The polygamma function `ψ⁽ⁿ⁾ x`, rounded in the direction `mode`.

For an IEEE descriptor and a finite argument that is not zero or a negative integer, a certified
result is `Numerics.polygamma n x` rounded once (`polygamma_eq_roundReal`), and a finite result
to nearest is within `u |v| + 2 η` of it (`polygamma_rounding`). `polygamma 0` is
`Model.digamma`.
-/
def polygamma (order : ℕ) (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt :=
  (polygammaChecked order x mode).1

/--
The flag of `polygammaChecked`: for an IEEE descriptor and a finite argument that is not zero or a
negative integer, `true` makes `polygamma n x mode` `ψ⁽ⁿ⁾ x` rounded once.
-/
def polygammaCertified (order : ℕ) (x : Model fmt) (mode : IEEERoundingMode := .nearest) :
    Bool :=
  (polygammaChecked order x mode).2

/-- `polygamma 0` is `digamma`. -/
theorem polygamma_zero (x : Model fmt) (mode : IEEERoundingMode := .nearest) :
    polygamma 0 x mode = digamma x mode := by
  simp [polygamma, polygammaChecked, polygammaRule, digamma, digammaChecked]

/-- At every finite operand that is not zero or a negative integer, the rule of `ψ⁽ⁿ⁾` delivers
`Numerics.polygamma n q`. -/
theorem polygammaRule_denotes (order : ℕ) (negative : Bool) {q : ℚ}
    (hq : ∀ m : ℕ, q ≠ -(m : ℚ)) :
    (polygammaRule order (.finite negative q)).Denotes (Numerics.polygamma order q) := by
  by_cases horder : order = 0
  · subst horder
    simp only [polygammaRule, ↓reduceDIte, Numerics.polygamma_zero]
    exact digammaRule_denotes negative hq
  · have hzero : q ≠ 0 := fun h => hq 0 (by simpa using h)
    simp only [polygammaRule, horder, ↓reduceDIte, hzero, not_pole_of_ne_neg_natCast hq,
      ↓reduceIte]
    refine ⟨Enclosure.converges_polygamma horder q, ?_⟩
    split_ifs with hpositive
    · have hreal : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hpositive
      by_cases heven : Even order
      · rw [decide_eq_true heven]
        exact AlgebraicRounding.signOf_of_neg
          ((Numerics.polygamma_neg_iff horder hreal).mpr heven)
      · rw [decide_eq_false heven]
        exact AlgebraicRounding.signOf_of_pos (lt_of_le_of_ne
          (not_lt.mp fun h => heven ((Numerics.polygamma_neg_iff horder hreal).mp h))
          (Numerics.polygamma_ne_zero horder hreal).symm)
    · exact AlgebraicRounding.signOf_none _

/-- The rule of `ψ⁽ⁿ⁾` at a finite operand that is not zero or a negative integer delivers a
positive zero for an exact zero. -/
theorem zeroSign_polygammaRule (order : ℕ) (negative : Bool) {q : ℚ}
    (hq : ∀ m : ℕ, q ≠ -(m : ℚ)) :
    (polygammaRule order (.finite negative q)).zeroSign = false := by
  by_cases horder : order = 0
  · subst horder
    simp only [polygammaRule, ↓reduceDIte]
    exact zeroSign_digammaRule negative hq
  · have hzero : q ≠ 0 := fun h => hq 0 (by simpa using h)
    simp only [polygammaRule, horder, ↓reduceDIte, hzero, not_pole_of_ne_neg_natCast hq,
      ↓reduceIte, Rule.zeroSign]

/--
**A certified `polygamma` is correctly rounded.** For an IEEE descriptor and a finite argument
with the exact value `q` that is not zero or a negative integer, a certified result is
`Numerics.polygamma n q` rounded once in the direction `mode`.
-/
theorem polygamma_eq_roundReal (order : ℕ) (hfmt : fmt.isIEEE = true) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (hpole : ∀ m : ℕ, q ≠ -(m : ℚ))
    (mode : IEEERoundingMode := .nearest)
    (hcertified : polygammaCertified order x mode = true) :
    polygamma order x mode = roundReal fmt mode (Numerics.polygamma order q) := by
  have h := LimitRounding.unary_eq_roundReal hfmt hq
    (polygammaRule_denotes order (signBit x) hpole) mode hcertified
  rw [polygamma, polygammaChecked, h, zeroSign_polygammaRule order _ hpole]

/-- A certified `polygamma` of a finite argument that is not zero or a negative integer meets
the contract `RoundsTo` of one rounding of `ψ⁽ⁿ⁾ q`, with a clear sign bit on a zero. -/
theorem polygamma_roundsTo (order : ℕ) (hfmt : fmt.isIEEE = true) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (hpole : ∀ m : ℕ, q ≠ -(m : ℚ))
    (mode : IEEERoundingMode := .nearest)
    (hcertified : polygammaCertified order x mode = true) :
    RoundsTo fmt mode (Numerics.polygamma order q) (decide (Numerics.polygamma order q < 0))
      (polygamma order x mode) :=
  LimitRounding.unary_roundsTo hfmt hq (polygammaRule_denotes order (signBit x) hpole)
    (Or.inr (zeroSign_polygammaRule order _ hpole)) mode hcertified

/--
**Every `polygamma` within the range is finite and accurate.** For an IEEE descriptor, a finite
argument that is not zero or a negative integer, and every direction: where `ψ⁽ⁿ⁾ x` is at least
half of `limitTolerance fmt` below the largest finite number in magnitude, the result is finite
and within `u |v| + 2 η` of it, certified or not.
-/
theorem polygamma_finite_rounding (order : ℕ) (hfmt : fmt.isIEEE = true) {x : Model fmt}
    (hx : isFinite x = true) (hpole : ∀ m : ℕ, toReal x ≠ -(m : ℝ))
    (hrange : |Numerics.polygamma order (toReal x)| +
      (AlgebraicRounding.limitTolerance fmt : ℝ) / 2 ≤ toReal (posMaxFinite fmt))
    (mode : IEEERoundingMode := .nearest) :
    isFinite (polygamma order x mode) = true ∧
      MixedError (toReal (polygamma order x mode)) (Numerics.polygamma order (toReal x))
        (unitRoundoffIn fmt mode) (2 * underflowErrorIn fmt mode) :=
  LimitRounding.unary_toReal_finite_rounding (F := Numerics.polygamma order) hfmt mode hx
    (fun _ hq => polygammaRule_denotes order (signBit x) (ne_neg_natCast_of_toReal hq hpole))
    hrange

/-- A finite `polygamma` of a finite argument that is not zero or a negative integer, to nearest
even, is within `u |v| + 2 η` of `v = ψ⁽ⁿ⁾ x`, with or without a certificate. -/
@[roundoff_rule] theorem polygamma_rounding (order : ℕ) (x : Model fmt)
    (hfmt : fmt.isIEEE = true) (hx : isFinite x = true)
    (hpole : ∀ m : ℕ, toReal x ≠ -(m : ℝ)) (hout : isFinite (polygamma order x) = true) :
    MixedError (toReal (polygamma order x)) (Numerics.polygamma order (toReal x))
      (unitRoundoffAt fmt) (2 * underflowErrorAt fmt) :=
  LimitRounding.unary_toReal_rounding (F := Numerics.polygamma order) hfmt hx
    (fun _ hq => polygammaRule_denotes order (signBit x) (ne_neg_natCast_of_toReal hq hpole))
    hout

/-- The same bound as an absolute error, for the absolute analysis of `roundoff`. -/
@[roundoff_rule] theorem abs_toReal_polygamma_sub_le (order : ℕ) (x : Model fmt)
    (hfmt : fmt.isIEEE = true) (hx : isFinite x = true)
    (hpole : ∀ m : ℕ, toReal x ≠ -(m : ℝ)) (hout : isFinite (polygamma order x) = true) :
    |toReal (polygamma order x) - Numerics.polygamma order (toReal x)| ≤
      unitRoundoffAt fmt * |Numerics.polygamma order (toReal x)| + 2 * underflowErrorAt fmt :=
  (polygamma_rounding order x hfmt hx hpole hout).bound

/-- `polygamma` of a finite argument that is not zero or a negative integer is finite when an
enclosure of `ψ⁽ⁿ⁾ x` stays one below the largest finite number. -/
@[roundoff_rule] theorem isFinite_polygamma_of_mixedError (order : ℕ) (x : Model fmt)
    (hfmt : fmt.isIEEE = true) (hx : isFinite x = true)
    (hpole : ∀ m : ℕ, toReal x ≠ -(m : ℝ)) {x₀ r a : ℝ}
    (bound : MixedError (Numerics.polygamma order (toReal x)) x₀ r a)
    (range : (1 + r) * |x₀| + a + 1 ≤ toReal (posMaxFinite fmt)) :
    isFinite (polygamma order x) = true :=
  LimitRounding.isFinite_unary_of_mixedError (F := Numerics.polygamma order) hfmt hx
    (fun _ hq => polygammaRule_denotes order (signBit x) (ne_neg_natCast_of_toReal hq hpole))
    bound range

end Model
end FloatLib.Floats.Formats.BinaryInterchange
