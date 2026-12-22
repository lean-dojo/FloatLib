/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLib.Tactic.Roundoff.Extension -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Limit.Proof
public import FloatLib.Numerics.Enclosure.Special.Zeta
public import FloatLib.Numerics.ErrorBound.Algebra
public import FloatLib.Numerics.MixedError.Basic
public import FloatLib.Tactic.Roundoff.Extension

/-!
# The Hurwitz zeta function

`Model.zeta s q mode` is the Hurwitz zeta function `Numerics.zeta s q = ∑ (i + q) ^ (-s)`, which
is the real part of Mathlib's `riemannZeta` at `q = 1`, for every binary `FloatFormat` and every
rounding direction. It is a function of two operands of `LimitRounding`: the real result is
known by the convergent enclosures `Enclosure.zeta`, from the Euler-Maclaurin formula, and it is
rounded once when an enclosure decides the rounding.

For an IEEE descriptor, a finite `s > 1` and a finite `q > 0`:

* `zeta_eq_roundReal`: a certified result (`zetaCertified`) is `ζ (s, q)` rounded once in the
  direction `mode`. `zeta_roundsTo` states it as the contract `RoundsTo`.
* `zeta_finite_rounding`: where `ζ (s, q)` is at least half of `limitTolerance fmt` below the
  largest finite number, the result is finite and within `u |v| + 2 η` of it, in every
  direction, certified or not.
* `zeta_rounding`, `abs_toReal_zeta_sub_le`, `isFinite_zeta_of_mixedError`: the bound of a
  finite result to nearest even, in the mixed and the absolute form, and its finiteness from an
  enclosure of the real result, as rules of `roundoff`. `Numerics.zeta_error` and
  `MixedError.zeta` carry the errors of both arguments through the real function: that of `s`
  times `zetaExponentSlope`, and that of `q` times `s₀ ζ (s₀ + 1, min q q₀)`.

The enclosures add Euler-Maclaurin terms whose number grows with `s`, so a call takes seconds:
about four for a binary64 `zeta 10 1` and seventeen for `zeta 100 1`.

Special values: `ζ (s, +∞) = +0` for `s > 1`, `s = +∞` included, and `ζ (+∞, q)` is `+0` for
`q > 1`, `1` at `q = 1` and `+∞` for `0 < q < 1`: the limits of the function in one argument at a
fixed value of the other, since `0 < ζ (s, q) ≤ q ^ (-s) + q ^ (1 - s) / (s - 1)` for `s > 1`.
`ζ (1, q) = +∞` for `q > 0` is the pole, and `ζ (1, +∞) = +∞` is a convention that takes the pole
first: it is the limit of `ζ (1, q)` as `q` grows, while `ζ (s, +∞) = +0` for every `s > 1`, and
`ζ (s, q)` has no limit as `s` tends to `1` and `q` to `+∞` together. The result is the default
NaN at `s < 1`, where the series diverges, at `q ≤ 0`, and at `s = -∞`, and a NaN operand gives
that NaN quieted. The divide-by-zero flag of the pole is not modelled.
-/

@[expose] public section

namespace FloatLib.Numerics

/-- For `s, s₀ > 1` and `q, q₀ > 0`, the Hurwitz zeta function passes on the error of its first
argument times `zetaExponentSlope` and that of its second argument times
`s₀ ζ (s₀ + 1, min q q₀)`, plus the local error of the result. -/
@[roundoff_rule] theorem zeta_error
    {s q s₀ q₀ result firstError secondError localError : ℝ} (hs : 1 < s) (hs₀ : 1 < s₀)
    (hq : 0 < q) (hq₀ : 0 < q₀) (hfirst : |s - s₀| ≤ firstError)
    (hsecond : |q - q₀| ≤ secondError) (hlocal : |result - zeta s q| ≤ localError) :
    |result - zeta s₀ q₀| ≤ zetaExponentSlope s s₀ q * firstError +
      s₀ * zeta (s₀ + 1) (min q q₀) * secondError + localError :=
  compose_error hlocal ((abs_zeta_sub_zeta_le hs hs₀ hq hq₀).trans (add_le_add
    (mul_le_mul_of_nonneg_left hfirst (zetaExponentSlope_nonneg hs hs₀ hq))
    (mul_le_mul_of_nonneg_left hsecond (mul_nonneg (by linarith)
      (zeta_pos (by linarith) (lt_min hq hq₀)).le))))

/-- For `s, s₀ > 1` and `q, q₀ > 0`, the Hurwitz zeta function turns mixed errors of its
arguments into the absolute error
`zetaExponentSlope s s₀ q (rs |s₀| + as) + s₀ ζ (s₀ + 1, min q q₀) (rq |q₀| + aq)`. -/
@[roundoff_rule] theorem MixedError.zeta {s s₀ rs as q q₀ rq aq : ℝ}
    (hs : MixedError s s₀ rs as) (hq : MixedError q q₀ rq aq) (hone : 1 < s) (hone₀ : 1 < s₀)
    (hpos : 0 < q) (hpos₀ : 0 < q₀) :
    MixedError (Numerics.zeta s q) (Numerics.zeta s₀ q₀) 0
      (zetaExponentSlope s s₀ q * (rs * |s₀| + as) +
        s₀ * Numerics.zeta (s₀ + 1) (min q q₀) * (rq * |q₀| + aq)) :=
  MixedError.of_abs_sub_le ((abs_zeta_sub_zeta_le hone hone₀ hpos hpos₀).trans (add_le_add
    (mul_le_mul_of_nonneg_left hs.bound (zetaExponentSlope_nonneg hone hone₀ hpos))
    (mul_le_mul_of_nonneg_left hq.bound (mul_nonneg (by linarith)
      (zeta_pos (by linarith) (lt_min hpos hpos₀)).le))))

end FloatLib.Numerics

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Numerics
open ComparisonRounding (Operand)
open LimitRounding (Rule binary)

variable {fmt : FloatFormat}

/--
The rules of `ζ (s, q)`: at finite `q > 0`, the enclosures `Enclosure.zeta` of `ζ (s, q)`, a
positive real, for `s > 1`, and `+∞` at the pole `s = 1`. `ζ (s, +∞)` is `+0` for `s > 1` and
`+∞` at `s = 1`, the pole taken first, and `ζ (+∞, q)` is `+0`, `1` or `+∞` as `q` is above, at
or below one, with `ζ (+∞, +∞) = +0`. Every other pair is invalid. From enclosures the result is
the real result rounded once where it is certified, and within the bound of a limit rounding
otherwise.
-/
def zetaRule : Operand → Operand → Rule
  | .finite _ s, .finite _ q =>
      if hq : 0 < q then
        if hs : 1 < s then
          .limit (Enclosure.zeta s q hq) ⟨_, Enclosure.converges_zeta hs hq⟩ (some false)
        else if s = 1 then .infinity false
        else .invalid
      else .invalid
  | .finite _ s, .infinite negative =>
      if negative then .invalid
      else if 1 < s then .zero false
      else if s = 1 then .infinity false
      else .invalid
  | .infinite negative, .finite _ q =>
      if negative then .invalid
      else if 1 < q then .zero false
      else if q = 1 then .rational 1
      else if 0 < q then .infinity false
      else .invalid
  | .infinite negativeS, .infinite negativeQ =>
      if negativeS || negativeQ then .invalid else .zero false

/--
`ζ (s, q)` with its certificate: the value and a flag. For an IEEE descriptor and finite arguments
`s > 1` and `q > 0`, a true flag makes the value `ζ (s, q)` rounded once (`zeta_eq_roundReal`). The
rules of the special values return `true` too.
-/
def zetaChecked (s q : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt × Bool :=
  binary zetaRule s q mode

/--
The Hurwitz zeta function `ζ (s, q)`, rounded in the direction `mode`.

For an IEEE descriptor, a finite `s > 1` and a finite `q > 0`, a certified result is
`Numerics.zeta s q = ∑ (i + q) ^ (-s)` rounded once (`zeta_eq_roundReal`), and a finite result
to nearest is within `u |v| + 2 η` of it (`zeta_rounding`). `ζ (1, q) = +∞`, and the result is
the default NaN at `s < 1` and at `q ≤ 0`.
-/
def zeta (s q : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt :=
  (zetaChecked s q mode).1

/--
The flag of `zetaChecked`: for an IEEE descriptor and finite arguments `s > 1` and `q > 0`, `true`
makes `zeta s q mode` `ζ (s, q)` rounded once.
-/
def zetaCertified (s q : Model fmt) (mode : IEEERoundingMode := .nearest) : Bool :=
  (zetaChecked s q mode).2

/-- At finite operands `s > 1` and `q > 0` the rule of `ζ` delivers `Numerics.zeta s q`. -/
theorem zetaRule_denotes (ss sq : Bool) {s q : ℚ} (hs : 1 < s) (hq : 0 < q) :
    (zetaRule (.finite ss s) (.finite sq q)).Denotes (Numerics.zeta s q) := by
  have hsreal : (1 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hqreal : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  simp only [zetaRule, hq, hs, ↓reduceDIte]
  exact ⟨Enclosure.converges_zeta hs hq,
    AlgebraicRounding.signOf_of_pos (Numerics.zeta_pos hsreal hqreal)⟩

/-- Finite operands with real values `s > 1` and `q > 0` have such rational values. -/
private theorem domain_of_toReal {s q : Model fmt} {u v : ℚ} (hs : toRat? s = some u)
    (hq : toRat? q = some v) (hone : 1 < toReal s) (hpos : 0 < toReal q) : 1 < u ∧ 0 < v := by
  rw [Algebraic.toReal_of_toRat?_eq_some hs] at hone
  rw [Algebraic.toReal_of_toRat?_eq_some hq] at hpos
  exact ⟨by exact_mod_cast hone, by exact_mod_cast hpos⟩

/--
**A certified `zeta` is correctly rounded.** For an IEEE descriptor and finite arguments with
the exact values `u > 1` and `v > 0`, a certified result is `ζ (u, v)` rounded once in the
direction `mode`.
-/
theorem zeta_eq_roundReal (hfmt : fmt.isIEEE = true) {s q : Model fmt} {u v : ℚ}
    (hs : toRat? s = some u) (hq : toRat? q = some v) (hu : 1 < u) (hv : 0 < v)
    (mode : IEEERoundingMode := .nearest) (hcertified : zetaCertified s q mode = true) :
    zeta s q mode = roundReal fmt mode (Numerics.zeta u v) := by
  have hureal : (1 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hvreal : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have h := LimitRounding.binary_eq_roundReal hfmt hs hq
    (zetaRule_denotes (signBit s) (signBit q) hu hv) mode hcertified
  rw [zeta, zetaChecked, h]
  exact roundReal_of_ne_zero fmt mode (Numerics.zeta_pos hureal hvreal).ne' _

/-- A certified `zeta` of finite arguments `s > 1` and `q > 0` meets the contract `RoundsTo` of
one rounding of `ζ (u, v)`, with a clear sign bit: the value is positive. -/
theorem zeta_roundsTo (hfmt : fmt.isIEEE = true) {s q : Model fmt} {u v : ℚ}
    (hs : toRat? s = some u) (hq : toRat? q = some v) (hu : 1 < u) (hv : 0 < v)
    (mode : IEEERoundingMode := .nearest) (hcertified : zetaCertified s q mode = true) :
    RoundsTo fmt mode (Numerics.zeta u v) false (zeta s q mode) := by
  have hureal : (1 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hvreal : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hpositive := Numerics.zeta_pos hureal hvreal
  have h := LimitRounding.binary_roundsTo hfmt hs hq
    (zetaRule_denotes (signBit s) (signBit q) hu hv) (Or.inl hpositive.ne') mode hcertified
  rwa [decide_eq_false (not_lt.mpr hpositive.le)] at h

/--
**Every `zeta` within the range is finite and accurate.** For an IEEE descriptor, finite
arguments `s > 1` and `q > 0` and every direction: where `ζ (s, q)` is at least half of
`limitTolerance fmt` below the largest finite number, the result is finite and within
`u |v| + 2 η` of it, certified or not.
-/
theorem zeta_finite_rounding (hfmt : fmt.isIEEE = true) {s q : Model fmt}
    (hs : isFinite s = true) (hq : isFinite q = true) (hone : 1 < toReal s)
    (hpos : 0 < toReal q)
    (hrange : |Numerics.zeta (toReal s) (toReal q)| +
      (AlgebraicRounding.limitTolerance fmt : ℝ) / 2 ≤ toReal (posMaxFinite fmt))
    (mode : IEEERoundingMode := .nearest) :
    isFinite (zeta s q mode) = true ∧
      MixedError (toReal (zeta s q mode)) (Numerics.zeta (toReal s) (toReal q))
        (unitRoundoffIn fmt mode) (2 * underflowErrorIn fmt mode) :=
  LimitRounding.binary_toReal_finite_rounding_of_abs_le (F := Numerics.zeta) hfmt mode hs hq
    (fun _ _ hu hv => zetaRule_denotes _ _ (domain_of_toReal hu hv hone hpos).1
      (domain_of_toReal hu hv hone hpos).2) hrange

/-- A finite `zeta` of finite arguments `s > 1` and `q > 0`, to nearest even, is within
`u |v| + 2 η` of `v = ζ (s, q)`, with or without a certificate. -/
@[roundoff_rule] theorem zeta_rounding (s q : Model fmt) (hfmt : fmt.isIEEE = true)
    (hs : isFinite s = true) (hq : isFinite q = true) (hone : 1 < toReal s) (hpos : 0 < toReal q)
    (hout : isFinite (zeta s q) = true) :
    MixedError (toReal (zeta s q)) (Numerics.zeta (toReal s) (toReal q)) (unitRoundoffAt fmt)
      (2 * underflowErrorAt fmt) :=
  LimitRounding.binary_toReal_rounding (F := Numerics.zeta) hfmt hs hq
    (fun _ _ hu hv => zetaRule_denotes _ _ (domain_of_toReal hu hv hone hpos).1
      (domain_of_toReal hu hv hone hpos).2) hout

/-- The same bound as an absolute error. -/
@[roundoff_rule] theorem abs_toReal_zeta_sub_le (s q : Model fmt) (hfmt : fmt.isIEEE = true)
    (hs : isFinite s = true) (hq : isFinite q = true) (hone : 1 < toReal s)
    (hpos : 0 < toReal q) (hout : isFinite (zeta s q) = true) :
    |toReal (zeta s q) - Numerics.zeta (toReal s) (toReal q)| ≤
      unitRoundoffAt fmt * |Numerics.zeta (toReal s) (toReal q)| + 2 * underflowErrorAt fmt :=
  (zeta_rounding s q hfmt hs hq hone hpos hout).bound

/-- For an IEEE descriptor, `zeta` of finite arguments `s > 1` and `q > 0` is finite when a
mixed bound of `ζ (s, q)` keeps it one below the largest finite number: `(1 + r) |v₀| + a + 1`
is at most that number. -/
@[roundoff_rule] theorem isFinite_zeta_of_mixedError (s q : Model fmt)
    (hfmt : fmt.isIEEE = true) (hs : isFinite s = true) (hq : isFinite q = true)
    (hone : 1 < toReal s) (hpos : 0 < toReal q) {v₀ r a : ℝ}
    (bound : MixedError (Numerics.zeta (toReal s) (toReal q)) v₀ r a)
    (range : (1 + r) * |v₀| + a + 1 ≤ toReal (posMaxFinite fmt)) :
    isFinite (zeta s q) = true := by
  have htolerance := AlgebraicRounding.limitTolerance_le_one fmt
  exact (zeta_finite_rounding hfmt hs hq hone hpos (by linarith [bound.abs_le])).1

end Model
end FloatLib.Floats.Formats.BinaryInterchange
