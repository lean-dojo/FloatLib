/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLib.Tactic.Roundoff.Extension -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Limit.Proof
public import FloatLib.Numerics.Enclosure.Elementary.LogAddExp
public import FloatLib.Numerics.ErrorBound.Algebra
public import FloatLib.Numerics.MixedError.Basic
public import FloatLib.Numerics.Reduction.Running
public import FloatLib.Tactic.Roundoff.Extension

/-!
# The logarithm of a sum of two exponentials, and its running reduction of a list

`Model.logAddExp x y mode` is `Numerics.logAddExp x y = log (exp x + exp y)`, with Mathlib's
logarithm and exponential, for every binary `FloatFormat` and every rounding direction. It is a
function of two operands of `LimitRounding`: the real result is known by the convergent
enclosures `Enclosure.logAddExp`, and it is rounded once when an enclosure decides the rounding.
`Model.cumLogSumExp` is the left scan of a list by it.

For an IEEE descriptor and finite arguments:

* `logAddExp_eq_roundReal`: a certified result (`logAddExpCertified`) is the real result rounded
  once in the direction `mode`. `logAddExp_roundsTo` states it as the contract `RoundsTo`.
* `logAddExp_finite_rounding`: where the real result is at least half of `limitTolerance fmt`
  below the largest finite number in magnitude, the result is finite and within `u |v| + 2 η`
  of it, in every direction, certified or not.
* `logAddExp_rounding`, `abs_toReal_logAddExp_sub_le`, `isFinite_logAddExp_of_mixedError`: the
  bound of a finite result to nearest even and its finiteness, as rules of `roundoff`. The
  rules `Numerics.logAddExp_error` and `MixedError.logAddExp` carry the errors of both
  arguments through the real function, which does not amplify them.

Special values: `+∞` where an operand is `+∞`, the value of the other operand where one is `-∞`
and the other finite, with `+0` for a zero of either sign, and `-∞` at two of them. A NaN
operand gives that NaN quieted.

`ExecComplex.logAddExp` is the function of complex operands, with four rounded operations. This
one is the real function rounded once where its result is certified (`logAddExp_eq_roundReal`),
and within the stated bound of it where the result is finite, certified or not.
-/

@[expose] public section

namespace FloatLib.Numerics

/-- The logarithm of a sum of two exponentials passes on the larger of the errors of its
arguments, unamplified. -/
@[roundoff_rule] theorem logAddExp_error
    {a b x y result firstError secondError localError : ℝ} (hfirst : |a - x| ≤ firstError)
    (hsecond : |b - y| ≤ secondError) (hlocal : |result - logAddExp a b| ≤ localError) :
    |result - logAddExp x y| ≤ max firstError secondError + localError :=
  compose_error hlocal
    ((abs_logAddExp_sub_logAddExp_le a b x y).trans (max_le_max hfirst hsecond))

/-- The logarithm of a sum of two exponentials turns mixed errors of its arguments into the
absolute error `max (rx |x₀| + ax) (ry |y₀| + ay)`, the larger of their bounds. -/
@[roundoff_rule] theorem MixedError.logAddExp {x x₀ rx ax y y₀ ry ay : ℝ}
    (hx : MixedError x x₀ rx ax) (hy : MixedError y y₀ ry ay) :
    MixedError (Numerics.logAddExp x y) (Numerics.logAddExp x₀ y₀) 0
      (max (rx * |x₀| + ax) (ry * |y₀| + ay)) :=
  MixedError.of_abs_sub_le
    ((abs_logAddExp_sub_logAddExp_le x y x₀ y₀).trans (max_le_max hx.bound hy.bound))

end FloatLib.Numerics

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Numerics
open ComparisonRounding (Operand)
open LimitRounding (Rule binary)

variable {fmt : FloatFormat}

/--
The rules of `log (exp x + exp y)`: at finite operands the enclosures `Enclosure.logAddExp` of the
real result, which is positive where an operand is not negative. With an operand `+∞` the result is
`+∞`, with one operand `-∞` it is the value of the other operand, `+0` for a zero of either sign,
and with two it is `-∞`. From enclosures the result is the real result rounded once where it is
certified, and within the bound of a limit rounding otherwise.
-/
def logAddExpRule : Operand → Operand → Rule
  | .finite _ x, .finite _ y =>
      .limit (Enclosure.logAddExp x y) ⟨_, Enclosure.converges_logAddExp x y⟩
        (if 0 ≤ max x y then some false else none)
  | .finite _ x, .infinite negative => if negative then .rational x else .infinity false
  | .infinite negative, .finite _ y => if negative then .rational y else .infinity false
  | .infinite first, .infinite second => .infinity (first && second)

/--
`log (exp x + exp y)` with its certificate: the value and a flag. For an IEEE descriptor and finite
arguments, a true flag makes the value the real result rounded once (`logAddExp_eq_roundReal`). The
rules of the special values return `true` too.
-/
def logAddExpChecked (x y : Model fmt) (mode : IEEERoundingMode := .nearest) :
    Model fmt × Bool :=
  binary logAddExpRule x y mode

/--
The logarithm `log (exp x + exp y)` of a sum of two exponentials, rounded in the direction
`mode`.

For an IEEE descriptor and finite arguments, a certified result is `Numerics.logAddExp x y`
rounded once (`logAddExp_eq_roundReal`), and a finite result to nearest is within
`u |v| + 2 η` of it (`logAddExp_rounding`).
-/
def logAddExp (x y : Model fmt) (mode : IEEERoundingMode := .nearest) : Model fmt :=
  (logAddExpChecked x y mode).1

/--
The flag of `logAddExpChecked`: for an IEEE descriptor and finite arguments, `true` makes
`logAddExp x y mode` the real result rounded once.
-/
def logAddExpCertified (x y : Model fmt) (mode : IEEERoundingMode := .nearest) : Bool :=
  (logAddExpChecked x y mode).2

/-- At finite operands the rule delivers `Numerics.logAddExp x y`. -/
theorem logAddExpRule_denotes (sx sy : Bool) (x y : ℚ) :
    (logAddExpRule (.finite sx x) (.finite sy y)).Denotes (Numerics.logAddExp x y) := by
  refine ⟨Enclosure.converges_logAddExp x y, ?_⟩
  split_ifs with h
  · have hmax : (0 : ℝ) ≤ max (x : ℝ) (y : ℝ) := by exact_mod_cast h
    exact AlgebraicRounding.signOf_of_pos
      (hmax.trans_lt (Numerics.max_lt_logAddExp (x : ℝ) (y : ℝ)))
  · exact AlgebraicRounding.signOf_none _

/-- The rule at finite operands delivers a positive zero for an exact zero. -/
theorem zeroSign_logAddExpRule (sx sy : Bool) (x y : ℚ) :
    (logAddExpRule (.finite sx x) (.finite sy y)).zeroSign = false :=
  rfl

/--
**A certified `logAddExp` is correctly rounded.** For an IEEE descriptor and finite arguments
with the exact values `p` and `q`, a certified result is `log (exp p + exp q)` rounded once in
the direction `mode`.
-/
theorem logAddExp_eq_roundReal (hfmt : fmt.isIEEE = true) {x y : Model fmt} {p q : ℚ}
    (hx : toRat? x = some p) (hy : toRat? y = some q) (mode : IEEERoundingMode := .nearest)
    (hcertified : logAddExpCertified x y mode = true) :
    logAddExp x y mode = roundReal fmt mode (Numerics.logAddExp p q) := by
  have h := LimitRounding.binary_eq_roundReal hfmt hx hy
    (logAddExpRule_denotes (signBit x) (signBit y) p q) mode hcertified
  rw [logAddExp, logAddExpChecked, h, zeroSign_logAddExpRule]

/-- For an IEEE descriptor, a certified `logAddExp` of finite arguments meets the contract
`RoundsTo` of one rounding of `log (exp p + exp q)`, with a clear sign bit on a zero. -/
theorem logAddExp_roundsTo (hfmt : fmt.isIEEE = true) {x y : Model fmt} {p q : ℚ}
    (hx : toRat? x = some p) (hy : toRat? y = some q) (mode : IEEERoundingMode := .nearest)
    (hcertified : logAddExpCertified x y mode = true) :
    RoundsTo fmt mode (Numerics.logAddExp p q) (decide (Numerics.logAddExp p q < 0))
      (logAddExp x y mode) :=
  LimitRounding.binary_roundsTo hfmt hx hy
    (logAddExpRule_denotes (signBit x) (signBit y) p q)
    (Or.inr (zeroSign_logAddExpRule _ _ p q)) mode hcertified

/--
**Every `logAddExp` within the range is finite and accurate.** For an IEEE descriptor, finite
arguments and every direction: where `log (exp x + exp y)` is at least half of
`limitTolerance fmt` below the largest finite number in magnitude, the result is finite and
within `u |v| + 2 η` of it, certified or not.
-/
theorem logAddExp_finite_rounding (hfmt : fmt.isIEEE = true) {x y : Model fmt}
    (hx : isFinite x = true) (hy : isFinite y = true)
    (hrange : |Numerics.logAddExp (toReal x) (toReal y)| +
      (AlgebraicRounding.limitTolerance fmt : ℝ) / 2 ≤ toReal (posMaxFinite fmt))
    (mode : IEEERoundingMode := .nearest) :
    isFinite (logAddExp x y mode) = true ∧
      MixedError (toReal (logAddExp x y mode)) (Numerics.logAddExp (toReal x) (toReal y))
        (unitRoundoffIn fmt mode) (2 * underflowErrorIn fmt mode) :=
  LimitRounding.binary_toReal_finite_rounding_of_abs_le (F := Numerics.logAddExp) hfmt mode
    hx hy (fun p q _ _ => logAddExpRule_denotes _ _ p q) hrange

/-- For an IEEE descriptor, a finite `logAddExp` of finite arguments, to nearest even, is within
`u |v| + 2 η` of `v = log (exp x + exp y)`, with or without a certificate. -/
@[roundoff_rule] theorem logAddExp_rounding (x y : Model fmt) (hfmt : fmt.isIEEE = true)
    (hx : isFinite x = true) (hy : isFinite y = true)
    (hout : isFinite (logAddExp x y) = true) :
    MixedError (toReal (logAddExp x y)) (Numerics.logAddExp (toReal x) (toReal y))
      (unitRoundoffAt fmt) (2 * underflowErrorAt fmt) :=
  LimitRounding.binary_toReal_rounding (F := Numerics.logAddExp) hfmt hx hy
    (fun p q _ _ => logAddExpRule_denotes _ _ p q) hout

/-- The same bound as an absolute error, for the absolute analysis of `roundoff`. -/
@[roundoff_rule] theorem abs_toReal_logAddExp_sub_le (x y : Model fmt)
    (hfmt : fmt.isIEEE = true) (hx : isFinite x = true) (hy : isFinite y = true)
    (hout : isFinite (logAddExp x y) = true) :
    |toReal (logAddExp x y) - Numerics.logAddExp (toReal x) (toReal y)| ≤
      unitRoundoffAt fmt * |Numerics.logAddExp (toReal x) (toReal y)| +
        2 * underflowErrorAt fmt :=
  (logAddExp_rounding x y hfmt hx hy hout).bound

/-- For an IEEE descriptor, `logAddExp` of finite arguments is finite when a mixed bound of
`log (exp x + exp y)` keeps it one below the largest finite number: `(1 + r) |v₀| + a + 1` is
at most that number. -/
@[roundoff_rule] theorem isFinite_logAddExp_of_mixedError (x y : Model fmt)
    (hfmt : fmt.isIEEE = true) (hx : isFinite x = true) (hy : isFinite y = true) {v₀ r a : ℝ}
    (bound : MixedError (Numerics.logAddExp (toReal x) (toReal y)) v₀ r a)
    (range : (1 + r) * |v₀| + a + 1 ≤ toReal (posMaxFinite fmt)) :
    isFinite (logAddExp x y) = true := by
  have htolerance := AlgebraicRounding.limitTolerance_le_one fmt
  exact (logAddExp_finite_rounding hfmt hx hy (by linarith [bound.abs_le])).1

/-! ## The running reduction of a list -/

/--
The left scan of a list by `logAddExp`: entry `k` is `logAddExp` reduced from the left over the
first `k + 1` entries, each step rounded in the direction `mode` (`cumLogSumExp_cons`). The
first entry is the first entry of the list, unchanged. It is `Numerics.runningReduction` by
`logAddExp`, which is written by structural recursion so that the kernel evaluates it.

In exact arithmetic entry `k` is the logarithm of the sum of the first `k + 1` exponentials
(`Numerics.exp_foldl_logAddExp`).
-/
def cumLogSumExp (values : List (Model fmt)) (mode : IEEERoundingMode := .nearest) :
    List (Model fmt) :=
  Numerics.runningReduction (fun total y => logAddExp total y mode) values

/-- The running reduction of a nonempty list is its scan by `logAddExp` from its first entry. -/
theorem cumLogSumExp_cons (x : Model fmt) (rest : List (Model fmt))
    (mode : IEEERoundingMode := .nearest) :
    cumLogSumExp (x :: rest) mode = rest.scanl (fun total y => logAddExp total y mode) x :=
  Numerics.runningReduction_cons _ x rest

/-- The running reduction has one entry for each entry of the list. -/
theorem length_cumLogSumExp (values : List (Model fmt)) (mode : IEEERoundingMode := .nearest) :
    (cumLogSumExp values mode).length = values.length :=
  Numerics.length_runningReduction _ values

/-- The last entry of the running reduction is the reduction of the whole list. -/
theorem getLast?_cumLogSumExp (x : Model fmt) (rest : List (Model fmt))
    (mode : IEEERoundingMode := .nearest) :
    (cumLogSumExp (x :: rest) mode).getLast? =
      some (rest.foldl (fun total y => logAddExp total y mode) x) :=
  Numerics.getLast?_runningReduction _ x rest

end Model
end FloatLib.Floats.Formats.BinaryInterchange
