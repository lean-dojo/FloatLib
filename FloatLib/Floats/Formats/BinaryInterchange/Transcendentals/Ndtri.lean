/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLib.Tactic.Roundoff.Extension -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Limit.Proof
public import FloatLib.Numerics.Enclosure.Special.Ndtri
public import FloatLib.Numerics.ErrorBound.Algebra
public import FloatLib.Numerics.MixedError.Basic
public import FloatLib.Tactic.Roundoff.Extension

/-!
# The inverse of the normal distribution function

`Model.ndtri x mode` is the inverse `Numerics.ndtri` of the normal distribution function,
Mathlib's `Function.invFun` of `Numerics.ndtr`, for every binary `FloatFormat` and every
rounding direction: the quantile function of the standard normal distribution. It is a function
of `LimitRounding`: the real result is known by the convergent enclosures `Enclosure.ndtri`,
which find it with enclosures of `ndtr`, and it is rounded once when an enclosure decides the
rounding.

For an IEEE descriptor and a finite argument strictly between zero and one:

* `ndtri_eq_roundReal`: a certified result (`ndtriCertified`) is `ndtri x` rounded once in the
  direction `mode`. `ndtri_roundsTo` states it as the contract `RoundsTo`.
* `ndtri_finite_rounding`: where `|ndtri x|` is at least half of `limitTolerance fmt` below the
  largest finite number, the result is finite and within `u |v| + 2 η` of `v = ndtri x`, in every
  direction, certified or not.
* `ndtri_rounding`, `abs_toReal_ndtri_sub_le`, `isFinite_ndtri_of_mixedError`: the bound of a
  finite result to nearest even, as rules that `roundoff` reads, and its finiteness from an
  enclosure of the real result. `ndtri_error` and `MixedError.ndtri` propagate the error of a
  computed argument with the slope bound `4 / m`, for the least `m` of the two arguments and
  their complements to one.

Special values: `ndtri (1 / 2) = +0`, `ndtri 0 = -∞`, `ndtri 1 = +∞`, the default NaN outside
`[0, 1]` and at the infinities, and a NaN gives that NaN quieted. The divide-by-zero flag at `0`
and `1` is not modelled.
-/

@[expose] public section

namespace FloatLib.Numerics

/-- The inverse of the normal distribution function amplifies the error of its argument by at
most `4 / m`, for the least `m` of the computed argument, the exact one, and their complements
to one. -/
@[roundoff_rule] theorem ndtri_error {a x result inputError localError : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hx0 : 0 < x) (hx1 : x < 1) (hinput : |a - x| ≤ inputError)
    (hlocal : |result - ndtri a| ≤ localError) :
    |result - ndtri x| ≤
      4 / min (min a (1 - a)) (min x (1 - x)) * inputError + localError :=
  compose_error hlocal ((abs_ndtri_sub_ndtri_le ha0 ha1 hx0 hx1).trans
    (mul_le_mul_of_nonneg_left hinput (div_nonneg (by norm_num)
      (le_min (le_min ha0.le (by linarith)) (le_min hx0.le (by linarith))))))

/-- The inverse of the normal distribution function turns a mixed error of an argument of
`(0, 1)` into the absolute error `4 / m (r |x₀| + a)`, for the least `m` of the two arguments
and their complements to one. -/
@[roundoff_rule] theorem MixedError.ndtri {x x₀ r a : ℝ} (h : MixedError x x₀ r a)
    (hx0 : 0 < x) (hx1 : x < 1) (hx₀0 : 0 < x₀) (hx₀1 : x₀ < 1) :
    MixedError (Numerics.ndtri x) (Numerics.ndtri x₀) 0
      (4 / min (min x (1 - x)) (min x₀ (1 - x₀)) * (r * |x₀| + a)) :=
  MixedError.of_abs_sub_le ((abs_ndtri_sub_ndtri_le hx0 hx1 hx₀0 hx₀1).trans
    (mul_le_mul_of_nonneg_left h.bound (div_nonneg (by norm_num)
      (le_min (le_min hx0.le (by linarith)) (le_min hx₀0.le (by linarith))))))

end FloatLib.Numerics

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Numerics
open ComparisonRounding (Operand)
open LimitRounding (Rule unary)

variable {fmt : FloatFormat}

/--
The rules of the inverse of the normal distribution function: `ndtri (1 / 2) = +0`, `ndtri 0 = -∞`,
`ndtri 1 = +∞`, the invalid result outside `[0, 1]` and at an infinity, and at every other operand
the enclosures `Enclosure.ndtri` of `ndtri x`. From enclosures the result is the real result rounded
once where it is certified, and within the bound of a limit rounding otherwise.
-/
def ndtriRule : Operand → Rule
  | .finite _ value =>
      if value = 1 / 2 then .zero false
      else if h : 0 < value ∧ value < 1 then
        .limit (Enclosure.ndtri value) ⟨_, Enclosure.converges_ndtri h.1 h.2⟩
          (some (decide (value < 1 / 2)))
      else if value = 0 then .infinity true
      else if value = 1 then .infinity false
      else .invalid
  | .infinite _ => .invalid

/--
The inverse of the normal distribution function with its certificate: the value and a flag. For an
IEEE descriptor and a finite argument strictly between zero and one, a true flag makes the value
`ndtri x` rounded once (`ndtri_eq_roundReal`). The rules of the special values return `true` too.
-/
def ndtriChecked (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt × Bool :=
  unary ndtriRule x mode

/--
The inverse `ndtri x` of the normal distribution function, rounded in the direction `mode`.

For an IEEE descriptor and a finite argument strictly between zero and one, a certified result
is `Numerics.ndtri x`, the inverse of `Numerics.ndtr`, rounded once (`ndtri_eq_roundReal`), and
a finite result to nearest is within `u |v| + 2 η` of it (`ndtri_rounding`).
`ndtri (1 / 2) = +0`, `ndtri 0 = -∞`, `ndtri 1 = +∞`, and the result is the default NaN outside
`[0, 1]`.
-/
def ndtri (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt :=
  (ndtriChecked x mode).1

/--
The flag of `ndtriChecked`: for an IEEE descriptor and a finite argument strictly between zero and
one, `true` makes `ndtri x mode` `ndtri x` rounded once.
-/
def ndtriCertified (x : Model fmt) (mode : IEEERoundingMode := .nearest) : Bool :=
  (ndtriChecked x mode).2

/-- At every finite operand strictly between zero and one, the rule of the inverse of the normal
distribution function delivers `Numerics.ndtri q`. -/
theorem ndtriRule_denotes (negative : Bool) {q : ℚ} (h0 : 0 < q) (h1 : q < 1) :
    (ndtriRule (.finite negative q)).Denotes (Numerics.ndtri q) := by
  have hreal0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast h0
  have hreal1 : (q : ℝ) < 1 := by exact_mod_cast h1
  simp only [ndtriRule, h0, h1, and_self, ↓reduceDIte]
  split_ifs with hhalf
  · change Numerics.ndtri (q : ℝ) = 0
    rw [hhalf]
    have hcast : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
    rw [hcast, Numerics.ndtri_half]
  · refine ⟨Enclosure.converges_ndtri h0 h1, ?_⟩
    rcases lt_or_gt_of_ne hhalf with hlow | hhigh
    · have hreal := Rat.cast_lt (K := ℝ).mpr hlow
      push_cast at hreal
      rw [decide_eq_true hlow]
      exact AlgebraicRounding.signOf_of_neg ((Numerics.ndtri_neg_iff hreal0 hreal1).mpr hreal)
    · have hreal := Rat.cast_lt (K := ℝ).mpr hhigh
      push_cast at hreal
      rw [decide_eq_false (not_lt.mpr hhigh.le)]
      exact AlgebraicRounding.signOf_of_pos ((Numerics.ndtri_pos_iff hreal0 hreal1).mpr hreal)

/-- A finite operand whose real value is strictly between zero and one has such a rational
value. -/
private theorem domain_of_toReal {x : Model fmt} {q : ℚ} (hq : toRat? x = some q)
    (h0 : 0 < toReal x) (h1 : toReal x < 1) : 0 < q ∧ q < 1 := by
  rw [Algebraic.toReal_of_toRat?_eq_some hq] at h0 h1
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

/-- A rational of `(0, 1)` other than a half has an inverse value other than zero. -/
private theorem ndtri_ne_zero {q : ℚ} (h0 : 0 < q) (h1 : q < 1) (hhalf : q ≠ 1 / 2) :
    Numerics.ndtri (q : ℝ) ≠ 0 := by
  have hreal0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast h0
  have hreal1 : (q : ℝ) < 1 := by exact_mod_cast h1
  intro hvalue
  have hreal := (Numerics.ndtri_eq_zero_iff hreal0 hreal1).mp hvalue
  have hcast : ((q : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by
    rw [hreal]
    norm_num
  exact hhalf (Rat.cast_injective hcast)

/--
**A certified `ndtri` is correctly rounded.** For an IEEE descriptor and a finite argument with
the exact value `q` strictly between zero and one, a certified result is `Numerics.ndtri q`
rounded once in the direction `mode`, with a clear sign bit on a zero.
-/
theorem ndtri_eq_roundReal (hfmt : fmt.isIEEE = true) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (h0 : 0 < q) (h1 : q < 1) (mode : IEEERoundingMode := .nearest)
    (hcertified : ndtriCertified x mode = true) :
    ndtri x mode = roundReal fmt mode (Numerics.ndtri q) := by
  have h := LimitRounding.unary_eq_roundReal hfmt hq (ndtriRule_denotes (signBit x) h0 h1) mode
    hcertified
  rw [ndtri, ndtriChecked, h]
  by_cases hhalf : q = 1 / 2
  · simp [ndtriRule, hhalf, Rule.zeroSign]
  · exact roundReal_of_ne_zero fmt mode (ndtri_ne_zero h0 h1 hhalf) _

/-- A certified `ndtri` of a finite argument strictly between zero and one meets the contract
`RoundsTo` of one rounding of `ndtri q`: the result is negative below a half, and at a half it
is `+0`. -/
theorem ndtri_roundsTo (hfmt : fmt.isIEEE = true) {x : Model fmt} {q : ℚ}
    (hq : toRat? x = some q) (h0 : 0 < q) (h1 : q < 1) (mode : IEEERoundingMode := .nearest)
    (hcertified : ndtriCertified x mode = true) :
    RoundsTo fmt mode (Numerics.ndtri q) (decide (q < 1 / 2)) (ndtri x mode) := by
  have hreal0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast h0
  have hreal1 : (q : ℝ) < 1 := by exact_mod_cast h1
  have hzero : Numerics.ndtri (q : ℝ) ≠ 0 ∨
      (ndtriRule (.finite (signBit x) q)).zeroSign = false := by
    by_cases hhalf : q = 1 / 2
    · exact Or.inr (by simp [ndtriRule, hhalf, Rule.zeroSign])
    · exact Or.inl (ndtri_ne_zero h0 h1 hhalf)
  have h := LimitRounding.unary_roundsTo hfmt hq (ndtriRule_denotes (signBit x) h0 h1) hzero
    mode hcertified
  have hsign : decide (Numerics.ndtri (q : ℝ) < 0) = decide (q < 1 / 2) := by
    rw [decide_eq_decide, Numerics.ndtri_neg_iff hreal0 hreal1]
    constructor
    · intro hlt
      have hcast : ((q : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := by
        push_cast
        exact hlt
      exact Rat.cast_lt.mp hcast
    · intro hlt
      have hcast := Rat.cast_lt (K := ℝ).mpr hlt
      push_cast at hcast
      exact hcast
  rwa [hsign] at h

/--
**Every `ndtri` within the range is finite and accurate.** For an IEEE descriptor, a finite
argument strictly between zero and one, and every direction: where `ndtri x` is at least half of
`limitTolerance fmt` below the largest finite number in magnitude, the result is finite and
within `u |v| + 2 η` of it, certified or not.
-/
theorem ndtri_finite_rounding (hfmt : fmt.isIEEE = true) {x : Model fmt}
    (hx : isFinite x = true) (h0 : 0 < toReal x) (h1 : toReal x < 1)
    (hrange : |Numerics.ndtri (toReal x)| +
      (AlgebraicRounding.limitTolerance fmt : ℝ) / 2 ≤ toReal (posMaxFinite fmt))
    (mode : IEEERoundingMode := .nearest) :
    isFinite (ndtri x mode) = true ∧
      MixedError (toReal (ndtri x mode)) (Numerics.ndtri (toReal x))
        (unitRoundoffIn fmt mode) (2 * underflowErrorIn fmt mode) :=
  LimitRounding.unary_toReal_finite_rounding (F := Numerics.ndtri) hfmt mode hx
    (fun _ hq => ndtriRule_denotes (signBit x) (domain_of_toReal hq h0 h1).1
      (domain_of_toReal hq h0 h1).2) hrange

/-- A finite `ndtri` of a finite argument strictly between zero and one, to nearest even, is
within `u |v| + 2 η` of `v = ndtri x`, with or without a certificate. -/
@[roundoff_rule] theorem ndtri_rounding (x : Model fmt) (hfmt : fmt.isIEEE = true)
    (hx : isFinite x = true) (h0 : 0 < toReal x) (h1 : toReal x < 1)
    (hout : isFinite (ndtri x) = true) :
    MixedError (toReal (ndtri x)) (Numerics.ndtri (toReal x)) (unitRoundoffAt fmt)
      (2 * underflowErrorAt fmt) :=
  LimitRounding.unary_toReal_rounding (F := Numerics.ndtri) hfmt hx
    (fun _ hq => ndtriRule_denotes (signBit x) (domain_of_toReal hq h0 h1).1
      (domain_of_toReal hq h0 h1).2) hout

/-- The same bound as an absolute error, for the absolute analysis of `roundoff`. -/
@[roundoff_rule] theorem abs_toReal_ndtri_sub_le (x : Model fmt) (hfmt : fmt.isIEEE = true)
    (hx : isFinite x = true) (h0 : 0 < toReal x) (h1 : toReal x < 1)
    (hout : isFinite (ndtri x) = true) :
    |toReal (ndtri x) - Numerics.ndtri (toReal x)| ≤
      unitRoundoffAt fmt * |Numerics.ndtri (toReal x)| + 2 * underflowErrorAt fmt :=
  (ndtri_rounding x hfmt hx h0 h1 hout).bound

/-- `ndtri` of a finite argument strictly between zero and one is finite when an enclosure of
`ndtri x` stays one below the largest finite number. -/
@[roundoff_rule] theorem isFinite_ndtri_of_mixedError (x : Model fmt)
    (hfmt : fmt.isIEEE = true) (hx : isFinite x = true) (h0 : 0 < toReal x)
    (h1 : toReal x < 1) {x₀ r a : ℝ} (bound : MixedError (Numerics.ndtri (toReal x)) x₀ r a)
    (range : (1 + r) * |x₀| + a + 1 ≤ toReal (posMaxFinite fmt)) :
    isFinite (ndtri x) = true :=
  LimitRounding.isFinite_unary_of_mixedError (F := Numerics.ndtri) hfmt hx
    (fun _ hq => ndtriRule_denotes (signBit x) (domain_of_toReal hq h0 h1).1
      (domain_of_toReal hq h0 h1).2) bound range

end Model
end FloatLib.Floats.Formats.BinaryInterchange
