/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.DecimalInterchange.Rounding.Comparison.Runtime
public import FloatLib.Floats.Formats.DecimalInterchange.Queries.Runtime
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Directed.Runtime -- shake: keep (public reexport)
public import FloatLib.Numerics.Enclosure.Constants.Runtime
public import FloatLib.Numerics.Enclosure.Expression.Closed
public meta import FloatLib.Tactic.IEEENames

/-!
# The recommended functions of IEEE 754-2019 §9.2 for decimal formats

The mathematical functions that IEEE 754-2019 §9.2 recommends, on a decimal `Datum` of any
`Format`, as total functions: every operand has a result, delivered as an `Outcome`, the datum
with its exception flags, in each of the five rounding directions of §4.3.

* The 26 functions of one argument that are the members of the enumeration `Function` of the
  binary formats: `exp2`, `exp10`, `log2`, `log10` with their `m1` and `p1` forms, the
  trigonometric functions in radians and in half-turns with their inverses, the hyperbolic
  functions with their inverses.
* `exp`, `expm1`, `log`, `logp1`.
* `powr`, `pow`, `compound`, `atan2`, `atan2Pi`.

`rSqrt`, `hypot`, `pown` and `rootn` are in `Arithmetic`.

A function is the rule table of the binary formats (`UnaryFunction.rule`, `powrRule`, `powRule`,
`compoundRule`, `angleRule`), which says what it
delivers at a finite operand and at an infinity and does not depend on the radix, applied by
the decimal `ComparisonRounding.unary` and `binary`. A real result is located by an exact
comparator of `Numerics.Exact` and rounded once by `ComparisonRounding.round`. The special
cases are those of ISO/IEC 9899:2024 (C23, N3220) F.10.1 to F.10.4 and, for `pow`, of
IEEE 754-2019 §9.2.1. A NaN operand gives the first NaN quieted, with `invalid` when an
operand is a signaling NaN, and for `powr` also when the base is below zero.

An exact result, a zero included, is the member of its cohort whose quantum exponent is
closest to the preferred quantum exponent of ISO/IEC 9899:2024 (N3220 5.2.5.3.4, Table 5.2),
within the quantum range of the format: `0` for the transcendental functions (the 30 functions
of one argument, `atan2` and `atan2Pi`), `⌊y × Q(x)⌋` for `pow` and `powr` (`powerPreferred`),
and `n × min(0, Q(x))` for `compound` (`compoundPreferred`), with `Q(x)` the quantum exponent
of `x` and `Q(±∞) = +∞`. So `pow (+∞) (-1)` is `+0` at the least quantum exponent, as
`Arithmetic.pown`, `rootn` and `rSqrt` give at an infinity and `Arithmetic.div` gives for
`x / ∞`. Where the formula has no value, a NaN operand of `pow` or `powr` or a product `0 × ∞`, a
finite result takes `0`, the choice that the note to the table suggests. So in decimal64
`exp 0` is `1`, `pow 1.5 2` is `2.25`, `pow 1.00 3` is `1.000000` and `sin (-0E-3)` is `-0` at
quantum exponent `0`, and in a layout whose largest quantum exponent is `-1`, `exp 0` is `1.0`.
An inexact result has the least possible quantum exponent, so its coefficient has all the
digits of the precision unless it is subnormal. `ComparisonRounding.deliver` makes this choice
for every function, from the preferred exponent that the function passes it.

Nothing limits the comparisons. To make them cheap, the comparator is asked through an
enclosure of the result where one is available (`enclose`, `ComparisonRounding.within`): an
expression of `Numerics.Interval` is evaluated on a binary grid finer than the decimal
precision, on a finer grid again when the result is small against the first, and only a
comparison that the enclosure does not decide reaches the exact comparator. The exponential,
the logarithm and the hyperbolic functions of the expression run on the binary-grid kernels,
whose cost follows the bits of the grid, and a power is the exponential of the exponent times
the logarithm of the base, with no exact power of the base (`enclosePower`). Where the result
at a tiny operand is tiny or needs the operand itself, the first grid is finer by the bits that
the operand lies below one (`bitsBelowOne`), with the series degree of the ordinary grid: for
the functions that vanish at zero and those whose expression takes a logarithm
(`operandBits`), for a power at its base, and for `atan2` and `atan2Pi` at `y / x` when `x` is
positive. So a tiny operand keeps the relative accuracy of an ordinary one, and the result of a
function that vanishes at zero, the logarithm of a tiny operand and the angle of a point next to
the positive `x` axis are enclosed as sharply as at operands of moderate size. The extra bits
stop at those of a tenth of the least quantum of the format, where an enclosure within that tenth
of zero decides the rounding: no operand of the format lies below it, and a quotient `y / x` far
below it takes the grid of that tenth. A result next to a number of the format or to a midpoint
between two takes one or two exact comparisons, and so does a function that is about its operand,
such as `sinh` or `asin`, at a tiny operand, which is a number of the format itself. The arcsine
on the grid is the arctangent of the exact quotient of its argument and the root of one less its
square, whose numerator and denominator each have about as many bits as the grid, so in
decimal128 `asin`, `asinPi`, `atan2` and `atan2Pi` at an operand (for the angles, `y / x`) below
about `1E-3000` take a second to a few seconds in Lean's interpreter.
`sin`, `cos` and `tan` of an argument beyond the bound `2 ^ 64` of `Function.enclosable` are
enclosed from the remainder of the argument modulo `π / 2`, which the cached `π / 2` with as
many more bits as the argument has puts in an interval as narrow as the grid (`encloseTurned`),
so the grid stays that of the precision whatever the magnitude of the argument. Any other
argument beyond the bounds of the enclosures (`Function.enclosable`, and `2 ^ 16` for `exp` and
`expm1`) takes exact comparisons at every step. In decimal32, decimal64 and decimal128 an
exponential or hyperbolic function of such an argument overflows or underflows, or lies closer
to `±1` than a unit in the last place.

`CorrectlyRounded.Proof` proves each function correctly rounded in every direction.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange.Transcendentals.CorrectlyRounded

open FloatLib.Numerics
open BinaryInterchange.Model.ComparisonRounding (Rule Operand)
open BinaryInterchange.Model.Transcendentals.CorrectlyRounded (Function UnaryFunction powrRule
  belowZero powRule compoundRule angleRule powerExpr powerEnclosable angleExpr)
open BinaryInterchange.Model.Transcendentals.Directed (expExpr logExpr)

/-- Number of cached enclosure depths of a prepared comparator, from the width of the format. -/
def levels (f : Format) : Nat :=
  f.bitWidth.log2 + 2

/--
An enclosure of the real number that `expression` denotes on the binary grid with
`bits + extra` bits after the binary point, or `none` when the evaluation has none. The variable
`i` of the expression stands for a real number in the `i`th interval of `inputs`. The degree of
the series is that of `bits`: a third of `bits` plus 16, and two thirds of it plus 16 for an
expression with a logarithm (`slow`). The `extra` bits keep the relative accuracy of `bits` bits
for an operand that lies that many bits below one; a series converges at such an operand at
least as fast as at the operands of moderate size that the degree is chosen for.
-/
def encloseAt (expression : Interval.Expr) (slow : Bool) (bits : Nat) (extra : Nat := 0)
    (inputs : List RationalInterval := []) : Option RationalInterval :=
  expression.gridEnclosureWith? inputs (bits + extra)
    ((if slow then 2 * bits else bits) / 3 + 16)

/--
Whether an enclosure is narrow enough for the comparisons of a rounding: it excludes zero and
its width is at most `10 ^ -(precision + 3)` of its magnitude, or it lies within a tenth of the
least quantum of zero, where every comparison of a rounding but the one with zero is decided.
-/
def sharp (f : Format) (interval : RationalInterval) : Bool :=
  let scale : ℚ := 10 ^ (f.precision + 3)
  let least : ℚ := (10 : ℚ) ^ (f.minQuantum - 1)
  decide ((0 < interval.lo ∧ (interval.hi - interval.lo) * scale ≤ interval.lo) ∨
    (interval.hi < 0 ∧ (interval.hi - interval.lo) * scale ≤ -interval.hi) ∨
    (-least < interval.lo ∧ interval.hi < least))

/--
The first enclosure that is `sharp` among those that `encloseOn` gives on the grids of `bits`,
`4 * bits`, `16 * bits`, ... bits, and the enclosure of the last grid after `steps` refinements
when none is.
-/
def refine (f : Format) (encloseOn : Nat → Option RationalInterval) :
    Nat → Nat → Option RationalInterval
  | 0, bits => encloseOn bits
  | steps + 1, bits =>
      match encloseOn bits with
      | some interval =>
          if sharp f interval then some interval else refine f encloseOn steps (4 * bits)
      | none => none

/-- The bits of the first grid of an enclosure: 40 beyond the bits of the decimal precision (ten
bits for three digits), which is enough for a result of ordinary magnitude. -/
def gridBits (f : Format) : Nat :=
  10 * f.precision / 3 + 40

/--
An enclosure of the real number that `expression` denotes, or `none` when the evaluation has
none, first on the grid of `gridBits f` bits and `extra` more (`encloseAt`). A result that is
small against that grid is enclosed on a grid with four times the bits, up to twice.
-/
def enclose (f : Format) (expression : Interval.Expr) (slow : Bool := false) (extra : Nat := 0) :
    Option RationalInterval :=
  refine f (fun bits => encloseAt expression slow bits extra) 2 (gridBits f)

/--
An enclosure of the reciprocal of the positive real number that `expression` denotes: the
reciprocals of the ends of an enclosure with a positive lower end.
-/
def encloseInverse (f : Format) (expression : Interval.Expr) (slow : Bool := false)
    (extra : Nat := 0) : Option RationalInterval :=
  (enclose f expression slow extra).bind fun interval =>
    if 0 < interval.lo then some ⟨1 / interval.hi, 1 / interval.lo⟩ else none

/-- An enclosure moved by a rational offset. -/
def shift (offset : ℚ) (interval : RationalInterval) : RationalInterval :=
  ⟨interval.lo + offset, interval.hi + offset⟩

/--
The enclosure of `base ^ exponent` for a positive base, when the power is `powerEnclosable`
within `2 ^ 16`: the exponential of `exponent * log base` on the grid, and for a power below one
the reciprocal of the power at `-exponent`, which is above one, so that a power of any magnitude
keeps the relative width of the grid. The grid is finer by the bits that the base lies below one,
which its logarithm needs, by the bits of the integer part of `|exponent|`, by which the product
multiplies the error of that logarithm, and by 17 for the squarings of an exponential of up to
`2 ^ 16` bits. No power of the base is formed exactly, so a base with a long numerator and
denominator costs no more than a short one, whatever the exponent.
-/
def enclosePower (f : Format) (base exponent : ℚ) : Option RationalInterval :=
  if powerEnclosable (2 ^ 16) base exponent then
    let extra := bitsBelowOne base + ((exponent.num.natAbs / exponent.den).log2 + 1) + 17
    if decide (base < 1) = decide (exponent < 0) then
      enclose f (powerExpr base exponent) true extra
    else encloseInverse f (powerExpr base (-exponent)) true extra
  else none

/--
The enclosure of `exp q`. The magnitude of the argument is split into the nearest integer and
a rest of magnitude at most a half, whose exponentials the grid encloses cheaply, and the
exponential of a negative argument is the reciprocal of the exponential of its magnitude.
-/
def encloseExp (f : Format) (q : ℚ) : Option RationalInterval :=
  let whole : ℤ := round |q|
  let magnitude : Interval.Expr :=
    .binary .mul (.unary .exp (.const whole)) (.unary .exp (.const (|q| - whole)))
  if q < 0 then encloseInverse f magnitude else enclose f magnitude

/-- `sinh`, `cosh` or `tanh` as a rational function of the exponential `e` of the argument:
`(e - 1 / e) / 2`, `(e + 1 / e) / 2` and `(e ^ 2 - 1) / (e ^ 2 + 1)`. -/
def hyperbolicOf (function : Function) (e : ℚ) : ℚ :=
  match function with
  | .sinh => (e - 1 / e) / 2
  | .cosh => (e + 1 / e) / 2
  | _ => (e ^ 2 - 1) / (e ^ 2 + 1)

/--
The enclosure of `sinh`, `cosh` or `tanh` from the enclosure of `exp |q|`: the three rational
functions of `hyperbolicOf` increase with the exponential from one on, so they map its ends to
the ends of an enclosure. `odd` says that the function is odd, and the ends are then negated
and exchanged for a negative operand.
-/
def encloseHyperbolic (f : Format) (function : Function) (odd : Bool) (q : ℚ) :
    Option RationalInterval :=
  (encloseExp f |q|).bind fun interval =>
    if 1 ≤ interval.lo then
      let lower := hyperbolicOf function interval.lo
      let upper := hyperbolicOf function interval.hi
      some (if odd = true ∧ q < 0 then ⟨-upper, -lower⟩ else ⟨lower, upper⟩)
    else none

/--
`sin (x + turns * π / 2)` as an expression of the variable `x` (variable zero): each quarter turn
takes the sine and the cosine of `x` to the cosine and the negated sine.
-/
def quarterSine (turns : ℤ) : Interval.Expr :=
  match (turns % 4).toNat with
  | 0 => .unary .sin (.var 0)
  | 1 => .unary .cos (.var 0)
  | 2 => .unary .neg (.unary .sin (.var 0))
  | _ => .unary .neg (.unary .cos (.var 0))

/--
`sin`, `cos` and `tan` of `x + turns * π / 2` as expressions of `x` (`quarterSine`): the cosine
is the sine a quarter turn on, and the tangent is the quotient of the two. The other members of
`Function` have none.
-/
def turnedExpr : Function → Option (ℤ → Interval.Expr)
  | .sin => some quarterSine
  | .cos => some fun turns => quarterSine (turns + 1)
  | .tan => some fun turns => .binary .div (quarterSine turns) (quarterSine (turns + 1))
  | _ => none

/--
An enclosure, on the grid of `bits` bits, of the number that `expression turns` denotes at the
remainder `x = q - turns * π / 2`, for the integer `turns` nearest to `q / h`. The lower bound
`h` of `π / 2` has `bits + log₂ |num q| + 2` fractional bits (`Constants.halfPiLower`, within two
units of its last place), which puts the remainder between two rationals about `2 ^ -bits`
apart, whatever the magnitude of `q`.
-/
def encloseTurnedAt (q : ℚ) (expression : ℤ → Interval.Expr) (bits : Nat) :
    Option RationalInterval :=
  let precision := bits + q.num.natAbs.log2 + 2
  let half : ℚ := (Enclosure.Constants.halfPiLower precision : ℚ) / 2 ^ precision
  let turns : ℤ := round (q / half)
  let lower := q - turns * half
  let upper := q - turns * (half + 2 / 2 ^ precision)
  encloseAt (expression turns) false bits (inputs := [⟨min lower upper, max lower upper⟩])

/--
The enclosure of `sin q`, `cos q` or `tan q` from the remainder of `q` modulo `π / 2`
(`turnedExpr`, `encloseTurnedAt`), first on the grid of `gridBits f` bits, and on a grid with
four times the bits, up to twice, for a result that is small against it. The other members of
`Function` have none.
-/
def encloseTurned (f : Format) (function : Function) (q : ℚ) : Option RationalInterval :=
  (turnedExpr function).bind fun expression =>
    refine f (encloseTurnedAt q expression) 2 (gridBits f)

/--
The extra bits of the first grid of an enclosure at the rational `q` in the format `f`: when
`resolves`, the bits that `|q|` lies below one (`bitsBelowOne`), at most those of a tenth of the
least quantum `10 ^ (minQuantum - 1)` of `f`, and none otherwise. A function of one argument
resolves its operand when it vanishes at zero, so that its result at a tiny `q` is about as small
as `q`, and when its expression takes a logarithm, which needs `q` itself; every other function is
close to its value at zero at a tiny `q`, which the ordinary grid encloses sharply. The angles
resolve `y / x` when `x` is positive. A nonzero operand of `f` lies above a tenth of its least
quantum, so the bound changes nothing for a function of one argument. It bounds the bits of a
quotient `y / x` far below it, whose angle the grid then encloses within that tenth of zero, the
enclosure that `sharp` accepts there.
-/
def operandBits (f : Format) (resolves : Bool) (q : ℚ) : Nat :=
  if resolves then min (bitsBelowOne |q|) (bitsBelowOne ((10 : ℚ) ^ (f.minQuantum - 1))) else 0

/--
The enclosure of a member of `Function` at a finite operand at which it is `enclosable` within
`2 ^ 16`. `exp2` and `exp10` are enclosed as powers (`enclosePower`), and so are `exp2m1` and
`exp10m1` at an operand of magnitude above one, with the one subtracted from the ends. `sinh`,
`cosh` and `tanh` of an operand of magnitude above one are enclosed from the exponential
(`encloseHyperbolic`). Every other expression of the operand is enclosed on a first grid finer by
`operandBits`, so that a tiny operand keeps the relative accuracy of an ordinary one. Beyond the
bounds of `enclosable`, `sin`, `cos` and `tan` are enclosed from the remainder of the operand
modulo `π / 2` (`encloseTurned`), and the other functions have no enclosure.
-/
def enclosure (f : Format) (function : Function) : Operand → Unit → Option RationalInterval
  | .finite _ q, _ =>
      if function.enclosable (2 ^ 16) q then
        let extra := operandBits f (function.vanishesAtZero || function.hasLogarithm) q
        match function with
        | .exp2 => enclosePower f 2 q
        | .exp10 => enclosePower f 10 q
        | .exp2m1 =>
            if |q| ≤ 1 then enclose f (Function.exp2m1.expr q) true extra
            else (enclosePower f 2 q).map (shift (-1))
        | .exp10m1 =>
            if |q| ≤ 1 then enclose f (Function.exp10m1.expr q) true extra
            else (enclosePower f 10 q).map (shift (-1))
        | .sinh =>
            if |q| ≤ 1 then enclose f (Function.sinh.expr q) false extra
            else encloseHyperbolic f .sinh true q
        | .cosh =>
            if |q| ≤ 1 then enclose f (Function.cosh.expr q) false extra
            else encloseHyperbolic f .cosh false q
        | .tanh =>
            if |q| ≤ 1 then enclose f (Function.tanh.expr q) false extra
            else encloseHyperbolic f .tanh true q
        | function => enclose f (function.expr q) function.hasLogarithm extra
      else encloseTurned f function q
  | .infinite _, _ => none

/--
The enclosure of `exp` or `expm1` at a finite operand of magnitude at most `2 ^ 16`: `encloseExp`
for `exp`, and for `expm1` at an operand of magnitude above one, with the one subtracted from
the ends. `expm1` at an operand of magnitude at most one, which vanishes at zero, is enclosed on a
first grid finer by `operandBits`.
-/
def expEnclosure (f : Format) (minusOne : Bool) : Operand → Unit → Option RationalInterval
  | .finite _ q, _ =>
      if |q| ≤ 2 ^ 16 then
        if minusOne = false then encloseExp f q
        else if |q| ≤ 1 then enclose f (expExpr true q) false (operandBits f true q)
        else (encloseExp f q).map (shift (-1))
      else none
  | .infinite _, _ => none

/-- The enclosure of the logarithm of `x + offset` at a finite operand inside the domain, on a
first grid finer by `operandBits` for an expression with a logarithm. -/
def logEnclosure (f : Format) (offset : ℚ) : Operand → Unit → Option RationalInterval
  | .finite _ q, _ =>
      if 0 < q + offset then enclose f (logExpr (q + offset)) true (operandBits f true q) else none
  | .infinite _, _ => none

/-- The optional decimal enclosure for a unary function at an exact operand. -/
def unaryEnclosure (f : Format) : UnaryFunction → Operand → Unit → Option RationalInterval
  | .recommended member => enclosure f member
  | .exp => expEnclosure f false
  | .expm1 => expEnclosure f true
  | .log => logEnclosure f 0
  | .logp1 => logEnclosure f 1

/-- Round the unary function in `mode`: the outcome of its rule, an exact result at the
preferred quantum exponent `0` of the transcendental functions. A zero operand of a function
with `f (±0) = ±0` gives the zero of its sign. The comparator decides any comparison the
enclosure does not. -/
def applyUnary (f : Format) (function : UnaryFunction) (mode : RoundingMode) (x : Datum) :
    Outcome :=
  ComparisonRounding.unary f (function.rule (levels f)) mode 0 x (unaryEnclosure f function)

/--
A recommended function of one argument on a decimal datum, rounded once in `mode`: the datum
with its flags. An exact result has the quantum exponent closest to `0` that its cohort has in
the format; a zero operand of a function that is zero at zero gives the zero of its sign. A NaN
gives that NaN quieted; every other operand gives the outcome of the function's rule.
-/
def apply (f : Format) (function : Function) (mode : RoundingMode) (x : Datum) : Outcome :=
  applyUnary f (.recommended function) mode x

ieee_recommended apply (f : Format) (mode : RoundingMode) (x : Datum) : Outcome :=
  fun function => apply f function mode x

/-! ## `exp`, `expm1`, `log` and `logp1` -/

/--
IEEE 754-2019 §9.2 `exp` (ISO/IEC 9899:2024 7.12.6.1, F.10.3.1) on a decimal datum: `e ^ x`
with one rounding in `mode`, the datum with its flags. `exp (±0)` is 1, `exp (-∞)` is `+0` and
`exp (+∞)` is `+∞`; an exact result has the quantum exponent closest to `0` in the format.
-/
def exp (f : Format) (mode : RoundingMode) (x : Datum) : Outcome :=
  applyUnary f .exp mode x

/--
IEEE 754-2019 §9.2 `expm1` (ISO/IEC 9899:2024 7.12.6.6, F.10.3.6) on a decimal datum:
`e ^ x - 1` with one rounding in `mode`, the datum with its flags. A zero operand gives the zero
of its sign, `expm1 (-∞)` is -1 and `expm1 (+∞)` is `+∞`; an exact result has the quantum
exponent closest to `0` in the format.
-/
def expm1 (f : Format) (mode : RoundingMode) (x : Datum) : Outcome :=
  applyUnary f .expm1 mode x

/--
IEEE 754-2019 §9.2 `log` (ISO/IEC 9899:2024 7.12.6.11, F.10.3.11) on a decimal datum: the
natural logarithm with one rounding in `mode`, the datum with its flags. `log (±0)` is `-∞`
with `divideByZero`, `log 1` is `+0`, a negative operand is invalid and `log (+∞)` is `+∞`; an
exact result has the quantum exponent closest to `0` in the format.
-/
def log (f : Format) (mode : RoundingMode) (x : Datum) : Outcome :=
  applyUnary f .log mode x

/--
IEEE 754-2019 §9.2 `logp1` (ISO/IEC 9899:2024 `log1p`, 7.12.6.14, F.10.3.14) on a decimal
datum: the natural logarithm of the exact `1 + x` with one rounding in `mode`, the datum with
its flags. A zero operand gives the zero of its sign. `logp1 (-1)` is `-∞` with `divideByZero`,
an operand below -1 is invalid and `logp1 (+∞)` is `+∞`; an exact result has the quantum
exponent closest to `0` in the format.
-/
def logp1 (f : Format) (mode : RoundingMode) (x : Datum) : Outcome :=
  applyUnary f .logp1 mode x

/-! ## Functions of two arguments -/

/--
The exponent `e` of a product `± m × 10 ^ e` of a natural number `m`, bounded so that the floor
of the product, brought into the quantum range of `f`, does not change (`powerPreferred_finite`):
`0` when `m` is zero; at most the bit length of `|minQuantum| + |maxQuantum|`, from which on the
product lies beyond every quantum exponent of `f`; and at least minus the bit length of `m`,
below which the product has a magnitude below one. So the power of ten that the product forms
is bounded by the format and by `m`, whatever `e` is.
-/
def powerExponent (f : Format) (m : Nat) (e : Int) : Int :=
  if m = 0 then 0
  else max (-((m.log2 + 1 : Nat) : Int))
    (min ((f.minQuantum.natAbs + f.maxQuantum.natAbs).log2 + 1 : Nat) e)

/--
The preferred quantum exponent of an exact `pow x y` or `powr x y` in the format `f`, from
ISO/IEC 9899:2024 Table 5.2: `⌊y × Q(x)⌋`, where `Q(x)` is the quantum exponent of `x` and an
infinity has quantum exponent `+∞` (N3220 5.2.5.3.4), brought into the quantum range of `f`.
For finite `x` and `y` it is the floor of the rational product (`powerPreferred_finite`); a
product `±∞` gives the largest or the least quantum exponent: an infinite `x` with a nonzero
`y`, and an infinite `y` with `Q(x) ≠ 0`. Where the formula has no value, a NaN operand or
`0 × ∞`, the exponent is `0`, the choice that the note to that table suggests, brought into the
range. The floor is taken at `y` with its exponent bounded by `powerExponent`, so no power of ten
beyond the range of `f` is formed, whatever the exponent of `y`.
-/
def powerPreferred (f : Format) (x y : Datum) : Int :=
  let unbounded (negative : Bool) : Int := if negative then f.minQuantum else f.maxQuantum
  match x, y with
  | .finite _ _ quantum, .finite negative coefficient exponent =>
      max f.minQuantum (min ⌊Datum.finiteValue negative coefficient
        (powerExponent f (coefficient * quantum.natAbs) exponent) * quantum⌋ f.maxQuantum)
  | .finite _ _ quantum, .infinity negative =>
      if quantum = 0 then max f.minQuantum (min 0 f.maxQuantum)
      else unbounded (negative != decide (quantum < 0))
  | .infinity _, .finite negative coefficient _ =>
      if coefficient = 0 then max f.minQuantum (min 0 f.maxQuantum) else unbounded negative
  | .infinity _, .infinity negative => unbounded negative
  | _, _ => max f.minQuantum (min 0 f.maxQuantum)

/--
The preferred quantum exponent of an exact `compound x n`, from ISO/IEC 9899:2024 Table 5.2:
`n × min(0, Q(x))` for a finite `x`, where `Q(x)` is the quantum exponent of `x`, and `0` for
an infinite `x`, whose quantum exponent is infinite, and for a NaN.
-/
def compoundPreferred (x : Datum) (n : Int) : Int :=
  match x with
  | .finite _ _ quantum => n * min 0 quantum
  | _ => 0

/--
The enclosure of a power at finite operands: `enclosePower` for a positive base, and for a
negative base with an integral exponent the enclosure of the power of its magnitude, negated
for an odd exponent.
-/
def powerEnclosure (f : Format) : Operand → Operand → Unit → Option RationalInterval
  | .finite _ base, .finite _ exponent, _ =>
      if 0 < base then enclosePower f base exponent
      else if exponent.den = 1 then
        (enclosePower f (-base) exponent).map fun interval =>
          if exponent.num % 2 = 1 then ⟨-interval.hi, -interval.lo⟩ else interval
      else none
  | _, _, _ => none

/--
IEEE 754-2019 §9.2 `powr` (ISO/IEC 9899:2024 7.12.7.7, F.10.4.7) on decimal data: `x ^ y` as
`exp (y * log x)` with one rounding in `mode`, for `x ≥ 0`, the datum with its flags. The
special cases are those of the binary `powr`: an `x` below zero is invalid with every `y`, and
with a NaN `y` it gives that NaN quieted, with `invalid`. An exact result has the quantum exponent
closest to `powerPreferred f x y` in the format.
-/
def powr (f : Format) (mode : RoundingMode) (x y : Datum) : Outcome :=
  match y with
  | .nan negative _ payload =>
      if (ComparisonRounding.operand? x).any belowZero then
        Arithmetic.nanResult f negative payload true
      else
        ComparisonRounding.binary f powrRule mode (powerPreferred f x y) x y (powerEnclosure f)
  | _ => ComparisonRounding.binary f powrRule mode (powerPreferred f x y) x y (powerEnclosure f)

/--
IEEE 754-2019 §9.2 `pow` (ISO/IEC 9899:2024 7.12.7.5, F.10.4.5) on decimal data: `x ^ y` with
one rounding in `mode`, the datum with its flags, with the special cases of §9.2.1.
`pow x (±0)` is 1 for every `x` but a signaling NaN, a quiet NaN included, and `pow 1 y` is 1
for every `y` but a signaling NaN, a quiet NaN included; with a signaling NaN there, as at every
other NaN operand, the result is the first NaN operand quieted, with `invalid` when an operand is
signaling; a finite negative `x` with a finite `y` that is not an integer is invalid.
An exact result has the quantum exponent closest to `powerPreferred f x y` in the format.
-/
def pow (f : Format) (mode : RoundingMode) (x y : Datum) : Outcome :=
  if (y.isZero = true ∧ x.isSignaling = false) ∨
      (x.toRat? = some 1 ∧ y.isSignaling = false) then
    ComparisonRounding.deliver f mode (powerPreferred f x y) (fun _ => none) (Rule.rational 1)
  else ComparisonRounding.binary f powRule mode (powerPreferred f x y) x y (powerEnclosure f)

/-- The enclosure of `compound` at a finite operand above -1: the enclosure of the power
`(1 + x) ^ n`. -/
def compoundEnclosure (f : Format) (n : ℤ) : Operand → Unit → Option RationalInterval
  | .finite _ rate, _ => enclosePower f (1 + rate) n
  | .infinite _, _ => none

/--
IEEE 754-2019 §9.2 `compound` (ISO/IEC 9899:2024 `compoundn`, 7.12.7.2, F.10.4.2) on a decimal
datum: `(1 + x) ^ n` for an integer `n`, from the exact `1 + x`, with one rounding in `mode`,
the datum with its flags. `compound x 0` is 1 for `x ≥ -1` and for a quiet NaN. An exact result
has the quantum exponent closest to `compoundPreferred x n` in the format.
-/
def compound (f : Format) (mode : RoundingMode) (x : Datum) (n : ℤ) : Outcome :=
  if n = 0 ∧ x.isNaN = true ∧ x.isSignaling = false then
    ComparisonRounding.deliver f mode (compoundPreferred x n) (fun _ => none) (Rule.rational 1)
  else
    ComparisonRounding.unary f (compoundRule n) mode (compoundPreferred x n) x
      (compoundEnclosure f n)

/-- The enclosure of an angle at finite operands with a nonzero `y`. For a positive `x` the first
grid is finer by `operandBits` at `y / x`, so that the angle of a point next to the positive `x`
axis, which is about `y / x`, keeps the relative accuracy of the grid. Below a tenth of the least
quantum of the format, where `operandBits` stops, its enclosure lies within that tenth of zero. -/
def angleEnclosure (f : Format) (halfTurns : Bool) :
    Operand → Operand → Unit → Option RationalInterval
  | .finite _ y, .finite _ x, _ =>
      if y ≠ 0 then
        enclose f (angleExpr halfTurns x y) false (operandBits f (decide (0 < x)) (y / x))
      else none
  | _, _, _ => none

/--
IEEE 754-2019 §9.2 `atan2` (ISO/IEC 9899:2024 7.12.4.4, F.10.1.4) on decimal data: the angle
of the point `(x, y)` in `[-π, π]`, with one rounding in `mode`, the datum with its flags. The
special cases of numbers are those of the binary `atan2`; a NaN operand gives the first NaN
operand quieted, with `invalid` when an operand is signaling. An exact result has the quantum
exponent closest to `0` in the format.
-/
def atan2 (f : Format) (mode : RoundingMode) (y x : Datum) : Outcome :=
  ComparisonRounding.binary f (angleRule false (levels f)) mode 0 y x (angleEnclosure f false)

/--
IEEE 754-2019 §9.2 `atan2Pi` (ISO/IEC 9899:2024 7.12.4.11, F.10.1.11) on decimal data:
`atan2 y x / π`, the angle of the point `(x, y)` in half-turns, with one rounding in `mode`,
the datum with its flags. An exact result has the quantum exponent closest to `0` in the format.
-/
def atan2Pi (f : Format) (mode : RoundingMode) (y x : Datum) : Outcome :=
  ComparisonRounding.binary f (angleRule true (levels f)) mode 0 y x (angleEnclosure f true)

end FloatLib.Floats.Formats.DecimalInterchange.Transcendentals.CorrectlyRounded
