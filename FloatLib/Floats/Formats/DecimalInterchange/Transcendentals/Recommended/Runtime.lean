/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.DecimalInterchange.Transcendentals.Enclosure.Runtime
public import FloatLib.Floats.Formats.DecimalInterchange.Transcendentals.CorrectlyRounded.Runtime
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Recommended.Runtime
public import FloatLib.Numerics.Enclosure.Expression.Closed
public meta import FloatLib.Tactic.IEEENames

/-!
# The recommended functions of IEEE 754-2019 §9.2 for decimal formats, certified

The 26 functions of one argument that §9.2 recommends (`exp2`, `exp10`, `log2`, `log10` with
their `m1` and `p1` forms, the trigonometric functions in radians and in half-turns with their
inverses, the hyperbolic functions with their inverses), on a decimal `Datum` of any `Format`.
The names are those of ISO/IEC 9899:2024 (C23, N3220) Annex F, Table F.2, and the functions are
the members of the enumeration `Function` that the binary formats use.

A function returns `some result` when an enclosure certifies the nearest-even rounding of the
real result, and `none` otherwise. The expression `Function.expr` of the function at the exact
value of the operand is enclosed on a binary grid finer than the decimal precision
(`Interval.Expr.gridEnclosure?`), with the exponential, the logarithm and the hyperbolic
functions on the binary-grid kernels, whose cost follows the bits of the grid, and the result is
accepted when both ends of the enclosure round to the same finite datum (`Enclosure.round?`), on
one of two grids. So a returned result is the
correctly rounded value (`Recommended.Proof`). It is the datum that the total function of
`Transcendentals.CorrectlyRounded` returns, cohort included (`exactCohort`): when the settled
datum has a coefficient that ends in a zero and a quantum exponent below the preferred one, the
comparator of the rule table of the function (`UnaryFunction.rule`, `compoundRule`, `powrRule`)
decides whether the result is exact, and an exact result is the member of its cohort closest to
the preferred quantum exponent of ISO/IEC 9899:2024 Table 5.2; an inexact one keeps the least
quantum exponent. The nonzero results of `expm1` and `logp1` at a nonzero rational operand are
never exact, so theirs keep the least quantum exponent.

`none` is returned for an operand that is not valid, a NaN or an infinity; outside the domain
of the enclosure (`Function.Domain`), poles included, except where the rule table gives an exact
zero; for an argument beyond `Function.enclosable` (of magnitude above
`2 ^ 16` for `exp2`, `exp2m1` and the hyperbolic functions, above `2 ^ 16 / 3.322` for `exp10` and
`exp10m1`, and above `2 ^ 64` for a trigonometric function); and when
neither enclosure settles the rounding: a result on a rounding boundary, an overflow, and a
result too small or too large in magnitude for the two grids. A nonzero exact result such as
`sinPi 0.5` is not on a boundary and is settled like the others, as `1E0`. An argument where the
rule table gives an exact zero, `cosPi` at a half-integer and `sinPi` and `tanPi` at an integer,
gives that zero at quantum exponent `0` brought into the quantum range of the format, before the
enclosure is tried. A zero operand of a function
with `f (±0) = ±0` gives the zero of its sign at quantum exponent `0` brought into the quantum
range of the format, the preferred quantum exponent of ISO/IEC 9899:2024 for these functions.
There are no flags and no rounding direction other than nearest-even.

`exp` and `log` use the same expression certificate (`applyExpr`); `powr` and `compound`
use `unary` with their own expressions. `expm1` and `logp1` are in `Certified.Runtime`. The same
functions, along with `atan2`, `atan2Pi` and `pow`, are total in
`Transcendentals.CorrectlyRounded`, with flags in all five rounding directions and an exact
result at the preferred quantum exponent of ISO/IEC 9899:2024; a result returned here is the
same datum.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange.Transcendentals.Certified

open FloatLib.Numerics
open BinaryInterchange.Model.Transcendentals.CorrectlyRounded (Function UnaryFunction)
open BinaryInterchange.Model.ComparisonRounding (Rule)

/--
The nearest-even rounding into `f` of the real number that `expression` denotes, when one
enclosure settles it: the enclosure `Interval.Expr.gridEnclosure?` on the grid and at the series
degree of `config`, whose exponential, logarithm and hyperbolic functions run on the binary-grid
kernels, and the datum is accepted when both ends of the enclosure round to it
(`Enclosure.round?`).
-/
def settle (f : Format) (expression : Interval.Expr) (config : Interval.Backend.Config) :
    Option Datum :=
  (expression.gridEnclosure? config.precision config.degree).bind (Enclosure.round? f)

/--
The two grids on which an enclosure is tried: 40 bits beyond the bits of the decimal precision
(ten bits for three digits), then twice that precision. The degree of the series is a third of
the precision plus 16, and two thirds of it plus 16 for an expression with a logarithm
(`slow`).
-/
def configs (f : Format) (slow : Bool) : List Interval.Backend.Config :=
  let bits := 10 * f.precision / 3 + 40
  let degree (precision : Nat) : Nat := (if slow then 2 * precision else precision) / 3 + 16
  [{ precision := bits, degree := degree bits },
    { precision := 2 * bits, degree := degree (2 * bits) }]

/-- The result of the first grid of `configs` whose enclosure settles the rounding. -/
def nearest? (f : Format) (expression : Interval.Expr) (slow : Bool := false) : Option Datum :=
  (configs f slow).findSome? (settle f expression)

/-- Whether the real number that `rule` locates is `value`: its comparator answers `eq` there, or
it is an exact zero and `value` is zero. -/
def ruleIsExactAt : Rule → ℚ → Bool
  | .real compare, value => compare value == .eq
  | .zero _, value => value == 0
  | _, _ => false

/--
The member of the cohort of a datum that an enclosure settled which the total function of
`Transcendentals.CorrectlyRounded` returns: a finite datum whose coefficient ends in a zero and
whose quantum exponent lies below `preferred` brought into range is the exact result when
`exact` says so of its value, and then it is the member of its cohort closest to `preferred`
(`preferredCohort`). Any other datum is its own result, the least quantum of an inexact one. The
exactness test runs only for a datum whose cohort can move.
-/
def exactCohort (f : Format) (preferred : Int) (exact : ℚ → Bool) : Datum → Datum
  | .finite s c q =>
      if c % 10 = 0 ∧ q < min preferred f.maxQuantum ∧ exact (Datum.finiteValue s c q) = true then
        preferredCohort f s c q preferred
      else .finite s c q
  | d => d

/-- Reject invalid and nonfinite operands before using a rational kernel. When `keepZero` is set,
a valid zero gives the zero of its sign at quantum exponent `0` brought into the quantum range of
the format (`preferredCohort`), without the kernel. -/
def onFinite (f : Format) (keepZero : Bool) (kernel : ℚ → Option Datum) (input : Datum) :
    Option Datum :=
  if ¬input.Valid f then none
  else if keepZero = true ∧ input.isZero = true then
    some (preferredCohort f input.isSignMinus 0 f.minQuantum 0)
  else input.toRat?.bind kernel

/--
A certified function of one operand, given by the expression of its value at an exact argument
and whether that expression has a logarithm, or `none` where the function is not enclosed: the
nearest-even rounding of the expression at the exact value of a valid finite operand, when an
enclosure settles it, in the cohort that `exactCohort` picks with the preferred quantum exponent
`preferred` and the exactness test of `rule` at the argument.
-/
def unary (f : Format) (preferred : Int) (rule : ℚ → Rule)
    (expression : ℚ → Option (Interval.Expr × Bool)) (input : Datum) : Option Datum :=
  onFinite f false (fun argument => ((expression argument).bind fun (enclosed, slow) =>
    nearest? f enclosed slow).map (exactCohort f preferred (ruleIsExactAt (rule argument)))) input

/-- Certify the expression of a unary function on its domain with the two grids of `configs`.
A function that is zero at zero gives a valid zero the zero of its sign at quantum exponent `0`
brought into the range of the format. An argument where the rule table of the function
(`UnaryFunction.rule`) gives an exact zero, as `cosPi` at a half-integer and `sinPi` and `tanPi`
at an integer, gives that zero at quantum exponent `0` brought into range, before the domain of
the enclosure is tested. A settled result is in the cohort that `exactCohort` picks, the one of
the total function, with the exactness test of the rule. -/
def applyExpr (f : Format) (function : UnaryFunction) (input : Datum) : Option Datum :=
  onFinite f function.vanishesAtZero (fun argument =>
    match function.rule (CorrectlyRounded.levels f) (.finite input.isSignMinus argument) with
    | .zero negative => some (preferredCohort f negative 0 f.minQuantum 0)
    | rule =>
        if function.Domain argument ∧ function.enclosable (2 ^ 16) argument = true then
          (nearest? f (function.expr argument) function.hasLogarithm).map
            (exactCohort f 0 (ruleIsExactAt rule))
        else none) input

/--
A recommended function of IEEE 754-2019 §9.2 on a decimal datum: the nearest-even rounding of
the real function at the operand when an enclosure certifies it. A zero operand of a function
that is zero at zero gives the zero of its sign at quantum exponent `0` brought into the range of
the format. The result is `none` for an operand that is not valid or not finite or not in the
domain of the function, and when no enclosure settles the rounding.
-/
def apply (f : Format) (function : Function) (input : Datum) : Option Datum :=
  applyExpr f (.recommended function) input

ieee_recommended certified apply (f : Format) (input : Datum) : Option Datum :=
  fun function => apply f function input

/--
IEEE 754-2019 §9.2 `exp` (ISO/IEC 9899:2024 7.12.6.1, F.10.3.1), certified: the nearest-even
rounding of `e ^ x` when an enclosure settles it, for an operand of magnitude at most `2 ^ 16`,
and `none` otherwise.
-/
def exp (f : Format) (input : Datum) : Option Datum :=
  applyExpr f .exp input

/--
IEEE 754-2019 §9.2 `log` (ISO/IEC 9899:2024 7.12.6.11, F.10.3.11), certified: the nearest-even
rounding of the natural logarithm of a positive operand when an enclosure settles it, and
`none` otherwise.
-/
def log (f : Format) (input : Datum) : Option Datum :=
  applyExpr f .log input

open BinaryInterchange.Model.Transcendentals.CorrectlyRounded
  (powerExpr powerEnclosable compoundRule) in
/--
IEEE 754-2019 §9.2 `compound` (ISO/IEC 9899:2024 `compoundn`, 7.12.7.2, F.10.4.2), certified:
the nearest-even rounding of `(1 + x) ^ n` for an operand above -1 when an enclosure settles
it, and `none` otherwise.
-/
def compound (f : Format) (input : Datum) (n : ℤ) : Option Datum :=
  unary f (CorrectlyRounded.compoundPreferred input n)
    (fun rate => compoundRule n (.finite input.isSignMinus rate)) (fun rate =>
    if powerEnclosable (2 ^ 16) (1 + rate) n then some (powerExpr (1 + rate) n, true)
    else none) input

open BinaryInterchange.Model.Transcendentals.CorrectlyRounded
  (powerExpr powerEnclosable powrRule) in
/--
IEEE 754-2019 §9.2 `powr` (ISO/IEC 9899:2024 7.12.7.7, F.10.4.7), certified: the nearest-even
rounding of `x ^ y` for a positive base and valid finite operands when an enclosure settles it,
and `none` otherwise.
-/
def powr (f : Format) (base exponent : Datum) : Option Datum :=
  if ¬exponent.Valid f then none
  else
    match exponent.toRat? with
    | none => none
    | some power =>
        unary f (CorrectlyRounded.powerPreferred f base exponent)
          (fun argument => powrRule (.finite base.isSignMinus argument)
            (.finite exponent.isSignMinus power)) (fun argument =>
          if powerEnclosable (2 ^ 16) argument power then some (powerExpr argument power, true)
          else none) base

end FloatLib.Floats.Formats.DecimalInterchange.Transcendentals.Certified
