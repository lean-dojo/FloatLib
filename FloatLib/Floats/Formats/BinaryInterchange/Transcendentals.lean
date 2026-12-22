/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.Directed.Proof -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.BinaryInterchange.Operations.PowerProof -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.CorrectlyRounded.Proof
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Directed.Proof
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Recommended.Proof
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Recommended.Through
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Trig
public import FloatLib.Numerics.Capabilities.Elementary

/-!
# Optional elementary functions for binary models

This module gives `Model fmt` the functions `exp`, `log`, `sinh`, `cosh`, `tanh`, `sin` and
`cos`, and installs the `Pow` and `MathFunctions` instances. The default kernels are
approximations: fixed-point range reduction, polynomial or series evaluation, and nearest-even
destination rounding. Their working precision follows `GenerationPolicy` and grows with the
argument where reduction needs it (sine and cosine near multiples of `pi / 2`, the exponential of
large arguments), but they carry no general real-error bound.

Powers do better. For an IEEE descriptor, `Model.pow` with a finite base and a finite integral
exponent is correctly rounded whenever its result is finite
(`Model.Power.toReal_pow_of_eq_intCast`). A finite positive base with any other finite exponent
goes to `Model.Transcendentals.Certified.pow`, and the result is correctly rounded whenever that
search settles (`Model.Power.pow_spec_of_certified`). A certified overflow gives the format's
overflow result. On a descriptor other than IEEE the §9.2 `CorrectlyRounded.pow` decides the
result. On an IEEE descriptor an exact result on a rounding boundary and an exhausted budget take
`Model.Power.scaledPow`, which rounds by exact comparisons with the powers of two of the base and
of the result kept apart. So every finite result at a finite positive base of an IEEE descriptor is
correctly rounded (`Model.Power.toReal_pow_of_pos`), and a non-integral exponent on the other
descriptors as well (`Model.Power.pow_roundsTo_of_not_isIEEE`).

The certified kernels `Model.Transcendentals.Certified.exp`, `log`, `expm1`, `logp1` and
`pow` refine rational enclosures and return `Except Certified.Failure (Model fmt)`. Every
accepted result is proved finite and equal to nearest-even rounding of the real function, and a
failure names its reason. `expm1` and `logp1` keep small results near zero because they
subtract or add one before any rounding. For `exp`, `log`, `expm1` and `logp1` the
`Contract` is instantiated on this executable success domain, while `pow` is covered by its own
theorems, `Model.Transcendentals.Certified.toReal_of_pow_eq_ok` and
`Model.Power.pow_spec_of_certified`. A `Certified.Budget` bounds the enclosure attempts. It does
not bound the total work, and a search that did not settle gives `inconclusive`.

`Model.Transcendentals.CorrectlyRounded.exp`, `log`, `expm1`, `logp1` and the weighted
exponential `expMul` always return a value. That is the search result when the search settles,
and otherwise the rounding decided by exact comparisons. For an IEEE descriptor and a finite input
in the domain, every finite result is correctly rounded, with no premise on the budget. A
non-finite input is outside that statement, since `exp (-∞)` is a finite zero. The
`MathFunctions` instance keeps the approximation kernels.

`Transcendentals.Recommended` adds the other functions that IEEE 754-2019 §9.2 recommends, in
the same namespace: `exp2`, `exp2m1`, `exp10`, `exp10m1`, `log2`, `log10`, `log2p1`, `log10p1`,
the trigonometric functions in radians and in half-turns with their inverses, the hyperbolic
functions with their inverses, `atan2`, `atan2Pi`, `powr`, `pow` and `compound`. They return the
value with its exception flags in the rounding direction they are given, and round the exact
result once by exact comparisons. For every descriptor, each rounding direction and a finite
operand in the function's domain whose real value is not zero, the result is the correctly rounded
real value when it fits, and the overflow result of the direction otherwise
(`CorrectlyRounded.Function.apply_roundsTo`). For an IEEE descriptor a finite result to
nearest-even is the rounded real value at every operand in the domain
(`Function.toReal_apply`). `Transcendentals.Directed` has `exp`, `expm1`, `log`
and `logp1` in that form, and `Algebraic.Directed` has `rSqrt`, `hypot`, `rootn`, `cbrt` and
`pown`. They are slower than the approximation kernels `sin`, `cos`, `sinh`, `cosh` and `tanh`
of this module, which have no error bound.

`Model.Transcendentals.CorrectlyRounded.mathFunctions` is the same dictionary with the correctly
rounded `exp` and `log` for an IEEE descriptor, and
`open scoped FloatLib.Floats.Formats.BinaryInterchange.CorrectlyRoundedMath` makes it the
instance.

Sine and cosine reduce their arguments with the Payne-Hanek reduction of
`Numerics.Enclosure.ArgumentReduction`, whose remainder error is proved. They reduce to the
destination precision plus 32 bits and read at most `2^21` bits of `2 / pi`. In a format with at
most 524,258 fraction bits, every finite argument below `2^(2^20)` stays within that limit, which
covers every exponent field of at most 21 bits with the conventional bias. An argument whose
reduction would need more bits, such as the largest ones of a 31-bit exponent field, or whose
permitted windows are all rejected, gives the format's invalid result. These APIs return no IEEE
status flags.

`Model.pi` is correctly rounded in every IEEE descriptor (`Model.toReal_pi_eq_roundAt`). One
lazily evaluated cache of proved constants in `Numerics.Enclosure.Constants` supplies the
`2 / pi` and `pi / 2` of sine and cosine reduction, the `log 2` of exponential reduction and of
generated configurations, the `log 2` of the certified power and of the correctly rounded
logarithm and weighted exponential searches, and the enclosure that `Model.pi` rounds. Two paths
compute their own constants. The exact comparators, among them the fallback of
`Model.pi`, build `pi / 4`, and `Model.Transcendentals.Certified.log` builds `log 2` through
`BinaryGrid.log`. For directed rounding through Arb/python-flint there is an optional adapter,
`FloatLibTests.Arb.ModelTranscendentals`.

Import `Transcendentals.Certified.Proof` alone for the certified model kernels, or
`Configured.Transcendentals` for the configured elementary functions. `import FloatLib` keeps
these binary operations opt-in, while the `MathFunctions` class and its host `Float` and real
instances are available by default. `#float_info` loads only `Contract`, through
`FloatInfo.BinaryInterchange.Profile`.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Numerics

/-- Deterministic floating-point exponentiation. -/
instance {fmt : FloatFormat} : Pow (Model fmt) (Model fmt) where
  pow := pow

/--
Generic deterministic transcendental and elementary functions.
`Transcendentals.CorrectlyRounded.mathFunctions` is the same dictionary with correctly rounded
`exp` and `log`.
-/
instance instMathFunctions {fmt : FloatFormat} : MathFunctions (Model fmt) where
  exp := exp
  tanh := tanh
  cosh := cosh
  sqrt := sqrt
  abs := abs
  log := log
  pi := pi fmt
  cos := cos
  sin := sin
  sinh := sinh

namespace Transcendentals.CorrectlyRounded

/--
The `MathFunctions` dictionary with correctly rounded `exp` and `log`. For an IEEE descriptor
they are `CorrectlyRounded.exp` and `CorrectlyRounded.log` with the default budget, and otherwise
the approximation kernels. The other fields are those of the default instance: `pi` is
`Model.pi`, and `sin`, `cos`, `sinh`, `cosh`, and `tanh` are the approximations. Pass it where a
dictionary is expected, or select it as the instance with
`open scoped FloatLib.Floats.Formats.BinaryInterchange.CorrectlyRoundedMath`.
-/
@[instance_reducible] def mathFunctions {fmt : FloatFormat} : MathFunctions (Model fmt) :=
  { Model.instMathFunctions with
    exp x := if fmt.isIEEE then CorrectlyRounded.exp x else Model.exp x
    log x := if fmt.isIEEE then CorrectlyRounded.log x else Model.log x }

/-- For an IEEE descriptor, the `exp` of `mathFunctions` is the correctly rounded exponential. -/
theorem mathFunctions_exp_of_isIEEE {fmt : FloatFormat} (hformat : fmt.isIEEE = true)
    (x : Model fmt) : MathFunctions.exp (self := mathFunctions) x = CorrectlyRounded.exp x :=
  ite_eq_left hformat

/-- For an IEEE descriptor, the `log` of `mathFunctions` is the correctly rounded logarithm. -/
theorem mathFunctions_log_of_isIEEE {fmt : FloatFormat} (hformat : fmt.isIEEE = true)
    (x : Model fmt) : MathFunctions.log (self := mathFunctions) x = CorrectlyRounded.log x :=
  ite_eq_left hformat

end Transcendentals.CorrectlyRounded

end Model

namespace CorrectlyRoundedMath

/--
Make `Model.Transcendentals.CorrectlyRounded.mathFunctions` the `MathFunctions` instance of
`Model fmt`, so generic code gets the correctly rounded `exp` and `log` on IEEE descriptors.
-/
scoped instance (priority := high) model {fmt : FloatFormat} :
    FloatLib.Numerics.MathFunctions (Model fmt) :=
  Model.Transcendentals.CorrectlyRounded.mathFunctions

end CorrectlyRoundedMath

end FloatLib.Floats.Formats.BinaryInterchange
