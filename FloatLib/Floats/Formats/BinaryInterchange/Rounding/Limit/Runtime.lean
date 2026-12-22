/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.Rounding.Limit
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Comparison.Runtime

/-!
# Functions whose values are limits of enclosures

`ComparisonRounding` builds a correctly rounded function from an exact comparator of its real
result. Many functions have none: whether `erf q` or `Γ q` is rational at a rational `q` is not
known, so no comparison with a rounding boundary is sure to end. What they do have is a sequence
of rational enclosures that converges to the result. `LimitRounding` builds a function from
that, for every binary `FloatFormat` and every `IEEERoundingMode`.

`Rule` is what such a function has at one operand: an exact zero or infinity, the invalid
result, an exactly known rational, or a convergent sequence of enclosures of a real. `unary`
applies a table of rules to an operand after the NaN rule of IEEE 754: a NaN gives that NaN
quieted. `binary` and `ternary` do the same for two and three operands. A function is its table
of rules and nothing else. The enclosures of a value on a rounding boundary can straddle it at
every precision, and a rule `rational` is rounded once: `betainc` gives one at `x = 1 / 2` and
equal parameters, where its value is `1 / 2`, and at whole-number parameters while
`x ^ (a + b - 1)` has at most `betaincExactBits` bits, where its value is a polynomial in `x`.

The result comes with a flag. For an IEEE descriptor and a rule that denotes the real `v`, a
true flag makes the result `v` rounded once, the contract of FloatLib's correctly rounded
functions. A limit is rounded by `AlgebraicRounding.roundLimit`, which sets the flag as soon as
an enclosure decides the rounding. Without the flag the result is the rounding of a real within
half of `limitTolerance fmt` of `v`, and the error of a finite result against `v` is bounded.
So a function of this kind always returns, and its error is bounded with or without the flag
(`LimitRounding.Proof`). The rules of the special values and a NaN operand return a true flag
too: the flag is a statement about a real function only where the rule denotes its value.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model.LimitRounding

open FloatLib.Numerics
open ComparisonRounding (Operand)

/-- What a function delivers at one operand, before rounding. -/
inductive Rule where
  /-- An exact zero of the given sign. -/
  | zero (negative : Bool)
  /-- An exact infinity of the given sign, as at a pole. -/
  | infinity (negative : Bool)
  /-- The invalid operation: the default NaN. -/
  | invalid
  /-- One rounding of an exactly known rational value. -/
  | rational (value : ℚ)
  /--
  The enclosures `intervals` of a real, which `converges` says exists, rounded by `roundLimit`:
  its flag tells a proved rounding of the limit from the bounded fallback.
  `sign = some negative` says that the limit is nonzero with that sign.
  -/
  | limit (intervals : Nat → RationalInterval)
      (converges : ∃ x : ℝ, RationalInterval.Converges intervals x) (sign : Option Bool)

namespace Rule

/-- The sign of the zero that a rule delivers for an exact zero: that of `zero`, and positive
otherwise. -/
def zeroSign : Rule → Bool
  | .zero negative => negative
  | _ => false

/--
The value that a rule delivers in a format and a rounding direction, with its certificate. A
zero, an infinity, the invalid result and a rational are always certified, and a limit when
`AlgebraicRounding.roundLimit` certifies it.
-/
def deliver (fmt : FloatFormat) (mode : IEEERoundingMode := .nearest) : Rule → Model fmt × Bool
  | .zero negative => (Model.zero fmt negative, true)
  | .infinity negative => (nativeOverflow fmt negative, true)
  | .invalid => (invalidResult fmt, true)
  | .rational value => (AlgebraicRounding.roundRat fmt mode value, true)
  | .limit intervals converges sign =>
      AlgebraicRounding.roundLimit fmt mode intervals converges sign

end Rule

/--
A function of one operand given by its table of rules, with its certificate: a NaN gives that
NaN quieted, and every other operand what its rule delivers.
-/
def unary {fmt : FloatFormat} (rule : Operand → Rule) (x : Model fmt)
    (mode : IEEERoundingMode := .nearest) : Model fmt × Bool :=
  match Operand.of? x with
  | some operand => (rule operand).deliver fmt mode
  | none => (quietNaN x, true)

/--
A function of two operands given by its table of rules, with its certificate: a NaN operand
gives that NaN quieted, a signaling one before a quiet one and the left before the right, and
every other pair what its rule delivers.
-/
def binary {fmt : FloatFormat} (rule : Operand → Operand → Rule) (x y : Model fmt)
    (mode : IEEERoundingMode := .nearest) : Model fmt × Bool :=
  match Operand.of? x, Operand.of? y with
  | some left, some right => (rule left right).deliver fmt mode
  | _, _ => ((chooseNaN2 x y).getD (invalidResult fmt), true)

/--
A function of three operands given by its table of rules, with its certificate: a NaN operand
gives that NaN quieted, a signaling one before a quiet one and the leftmost first, and every
other triple what its rule delivers.
-/
def ternary {fmt : FloatFormat} (rule : Operand → Operand → Operand → Rule) (x y z : Model fmt)
    (mode : IEEERoundingMode := .nearest) : Model fmt × Bool :=
  match Operand.of? x, Operand.of? y, Operand.of? z with
  | some first, some second, some third => (rule first second third).deliver fmt mode
  | _, _, _ => ((chooseNaN3 x y z).getD (invalidResult fmt), true)

end FloatLib.Floats.Formats.BinaryInterchange.Model.LimitRounding
