/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Dyadic.Decode
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Directed.Dyadic
public import FloatLib.Floats.Formats.BinaryInterchange.Status.Runtime

/-!
# Executable policy-aware binary quantization

A format's bit patterns don't decide how a value is written into it. E4M3 has one fixed set of
bit patterns, yet it supports both saturating and non-saturating conversions, and hardware may
flush a subnormal result to zero even when the storage format can represent that subnormal. So
this module keeps the encoding policy and the operation policy apart.

`QuantizationPolicy` records the three choices you need when an exact rational is written into a
binary format:

1. integer rounding at the discarded-bit boundary,
2. behavior beyond the largest finite magnitude,
3. gradual underflow, or one of two flush-to-zero rules applied after rounding.

Everything runs in natural-number arithmetic and never passes through a host float. Given
`entropy`, the local stochastic choice in `roundQuot` is deterministic, and it is unbiased when
`entropy % den` is uniform. That alone doesn't give a global unbiasedness theorem for
quantization with saturation, overflow or flush-to-zero.

There are two engines. `roundDyadicGeneral` always runs the rational policy algorithm below. The
ordinary `roundDyadic` entry point sends the six `IEEERoundingMode` choices with native overflow
and gradual underflow to the shift-based rounders in `Rounding.Directed.Dyadic`, and every other
policy goes to the general engine. Because the two implementations are independent, the agreement
theorems in `Rounding.Policy.Agreement` and `Rounding.Policy.NearestAwayAgreement` don't hold
merely by delegation.

Both engines resolve overflow through `directedOverflow`. A finite-with-NaN encoding such as
E4M3 therefore saturates to its largest finite value in the truncating direction, and produces
its NaN word only when the direction carries the magnitude past that value.

References:

* IEEE 754-2019, Sections 4.3 and 7.4, for directed and nearest rounding and overflow behavior.
* Open Compute Project, *8-bit Floating Point Specification (OFP8), Revision 1.0*, Section 5.2,
  <https://www.opencompute.org/documents/ocp-8-bit-floating-point-specification-ofp8-revision-1-0-2023-12-01-pdf-1>.
* NVIDIA, *CUDA Math API: FP8 Conversion and Data Movement*, for `NOSAT` and `SATFINITE`,
  <https://docs.nvidia.com/cuda/cuda-math-api/cuda_math_api/group__CUDA__MATH__FP8__MISC.html>.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model

open FloatLib.Numerics

namespace Policy

/--
Round `num / den` to a natural number according to `mode`.

`sign` is needed only by the two infinity-directed modes. Rounding away from zero takes the upper
integer of every inexact quotient. For stochastic rounding with `den > 0`,
`entropy % den < num % den` chooses the upper integer. A uniform `entropy % den` therefore selects
the upper value with probability equal to the fractional part of `num / den`.
-/
@[inline] def roundQuot (mode : RoundingMode) (sign : Bool) (entropy num den : Nat) : Nat :=
  let quotient := num / den
  let remainder := num % den
  if remainder == 0 then
    quotient
  else
    match mode with
    | .nearest =>
        let twice := 2 * remainder
        if twice < den then quotient
        else if twice > den then quotient + 1
        else if quotient % 2 == 0 then quotient else quotient + 1
    | .nearestAway =>
        if 2 * remainder < den then quotient else quotient + 1
    | .towardZero => quotient
    | .up => if sign then quotient else quotient + 1
    | .down => if sign then quotient + 1 else quotient
    | .away => quotient + 1
    | .stochastic => if entropy % den < remainder then quotient + 1 else quotient

/--
The `IEEERoundingMode` constructor with the same direction as `mode`, when available.

That type has no stochastic constructor, so stochastic rounding maps to `none`.
-/
def ieeeRoundingMode? : RoundingMode → Option IEEERoundingMode
  | .nearest => some .nearest
  | .nearestAway => some .nearestAway
  | .towardZero => some .towardZero
  | .up => some .up
  | .down => some .down
  | .away => some .away
  | .stochastic => none

/--
The `IEEERoundingMode` direction that `policy` reduces to, if any.

This returns a direction when overflow is native, underflow is gradual, and the rounding mode
has an `IEEERoundingMode` constructor. `roundDyadic` executes such policies with the directed
rounders instead of the general engine.
-/
def policyIEEERoundingMode? (policy : QuantizationPolicy) : Option IEEERoundingMode :=
  match policy.overflow, policy.underflow with
  | .native, .gradual => ieeeRoundingMode? policy.rounding
  | .native, .flushToZero | .native, .flushTinyAfterRounding | .saturate, _ => none

/--
Whether an overflowing magnitude of sign `sign` is carried upward under `mode`.

This is the direction test of IEEE 754-2019 Section 7.4 on the policy vocabulary, as in
`directedOverflow`. Rounding away from zero carries every magnitude upward, and stochastic rounding
overflows as the nearest modes do.
-/
@[inline] def overflowRoundsMagnitudeUp (mode : RoundingMode) (sign : Bool) : Bool :=
  match mode with
  | .towardZero => false
  | .up => !sign
  | .down => sign
  | .nearest | .nearestAway | .away | .stochastic => true

/--
Whether a positive magnitude below half the least subnormal rounds up to that subnormal.

The answer is `none` for stochastic rounding, where it depends on the entropy. Nearest modes and
toward-zero rounding take such a magnitude to zero. Rounding away from zero takes it to the least
subnormal, and so do the two infinity-directed modes when the direction carries the magnitude away
from zero.
-/
@[inline] def tinyRoundsMagnitudeUp? (mode : RoundingMode) (sign : Bool) : Option Bool :=
  match mode with
  | .up => some (!sign)
  | .down => some sign
  | .away => some true
  | .nearest | .nearestAway | .towardZero => some false
  | .stochastic => none

/--
Result selected by a magnitude overflow.

With `.saturate` the result is the largest finite value of the requested sign. With `.native` the
direction rule of `directedOverflow` applies: a magnitude carried upward becomes the format's
native overflow value (signed infinity for the IEEE encoding, the NaN word for the two
finite-with-NaN encodings, the largest finite value for the fully finite encoding) and a magnitude
carried downward becomes the largest finite value of the requested sign.
-/
@[inline] def overflowResult (fmt : FloatFormat) (mode : OverflowMode)
    (rounding : RoundingMode) (sign : Bool) : Model fmt :=
  match mode with
  | .saturate => Model.maxFinite fmt sign
  | .native => directedOverflow fmt sign (overflowRoundsMagnitudeUp rounding sign)

/--
Apply output flush-to-zero after gradual rounding has selected the encoding `x`.

`.flushToZero` replaces a subnormal `x` with the zero of its sign. `.flushTinyAfterRounding`
replaces `x` with that zero when `tiny` holds. The caller passes as `tiny` whether the exact value
is tiny after rounding (`tinyAfterRounding`); the default judges the delivered encoding alone.
-/
@[inline] def applyUnderflow (fmt : FloatFormat) (mode : UnderflowMode)
    (x : Model fmt) (tiny : Bool := isTinyAfterRounding x) : Model fmt :=
  match mode with
  | .gradual => x
  | .flushToZero =>
      if Model.isSubnormal x then Model.zero fmt (Model.signBit x) else x
  | .flushTinyAfterRounding =>
      if tiny then Model.zero fmt (Model.signBit x) else x

/--
Whether the exact magnitude `num / den` of sign `sign` is tiny after rounding under `rounding`,
given its gradually rounded encoding `rounded`.

For the six `IEEERoundingMode` directions this is IEEE 754-2019 tininess after rounding,
`rationalIsTinyAfterRoundingScaled`: rounding to the destination precision with an unbounded
exponent range gives a magnitude below the smallest normal. Stochastic rounding has no such
direction, and a second random draw on the unbounded grid would not be coupled with the draw that
chose `rounded`. So for stochastic rounding the delivered encoding decides: it is tiny when it is a
zero or a subnormal (`isTinyAfterRounding`), which keeps every flushed result free of subnormals.
-/
@[inline] def tinyAfterRounding (fmt : FloatFormat) (rounding : RoundingMode) (sign : Bool)
    (num den : Nat) (rounded : Model fmt) : Bool :=
  match ieeeRoundingMode? rounding with
  | some mode => rationalIsTinyAfterRoundingScaled fmt mode sign num den 0 rounded
  | none => isTinyAfterRounding rounded

/--
Round the nonnegative rational magnitude `num / den` into `fmt` with the requested sign.

This is the statically checked arithmetic core, used once a caller has established `den > 0`.
Below half the least subnormal the rounding direction alone decides the result, so the subnormal
alignment shift is never built for such inputs. Stochastic rounding is the exception. Its outcome
depends on the exact remainder, so it does shift `num` by the full alignment
`fmt.exponentBias + fmt.fracWidth - 1`.
-/
def roundRatGeneralOfDenNeZero (fmt : FloatFormat) (policy : QuantizationPolicy) (entropy : Nat)
    (sign : Bool) (num den : Nat) (_hden : den ≠ 0) : Model fmt :=
  let precision := fmt.fracWidth
  let minNormal := fmt.minNormalExponent
  let maxNormal := fmt.maxNormalExponent
  let overflow := overflowResult fmt policy.overflow policy.rounding sign
  let gradual : Model fmt :=
    if num == 0 then
      Model.zero fmt sign
    else
      let exponent := Numerics.RationalBinary.floorLog2 num den
      if exponent > maxNormal then
        overflow
      else if exponent < minNormal then
        let tiny :=
          if exponent + 1 < fmt.minSubnormalExponent then
            tinyRoundsMagnitudeUp? policy.rounding sign
          else
            none
        match tiny with
        | some true => Model.ofFields fmt sign 0 1
        | some false => Model.zero fmt sign
        | none =>
            let shift := fmt.subnormalAlignExp
            let fraction :=
              roundQuot policy.rounding sign entropy (Nat.shiftLeft num shift) den
            Model.packRoundedSubnormal fmt sign (Model.zero fmt sign) fraction
      else
        let shift : Int := Int.ofNat precision - exponent
        let rounded := Numerics.RationalBinary.applyScaled (roundQuot policy.rounding sign entropy)
          num den shift
        Model.packRoundedNormal fmt sign overflow exponent rounded
  applyUnderflow fmt policy.underflow gradual
    (tinyAfterRounding fmt policy.rounding sign num den gradual)

/--
Round the nonnegative rational magnitude `num / den` into `fmt` with the requested sign.

A zero denominator returns `none`. Otherwise the function first performs gradual quantization and
then applies `policy.underflow`. The order matters at the normal/subnormal boundary, where a value
below the smallest normal can still round up to that normal value: `.flushToZero` keeps that
value, and `.flushTinyAfterRounding` flushes it when the value is tiny after rounding.
-/
def roundRatGeneral (fmt : FloatFormat) (policy : QuantizationPolicy) (entropy : Nat)
    (sign : Bool) (num den : Nat) : Option (Model fmt) :=
  if hden : den = 0 then
    none
  else
    some (roundRatGeneralOfDenNeZero fmt policy entropy sign num den hden)

/--
Round an exact rational magnitude into `fmt` under `policy`.

Nearest-even with native overflow and gradual underflow is the canonical `Model.roundRat`
operation for every complete format descriptor. Other rounding, overflow, or underflow policies
use the general algorithm above. A zero denominator returns `none` uniformly, including for
finite-only formats that have no NaN encoding.
-/
def roundRat (fmt : FloatFormat) (policy : QuantizationPolicy) (entropy : Nat)
    (sign : Bool) (num den : Nat) : Option (Model fmt) :=
  if hden : den = 0 then
    none
  else if policy == QuantizationPolicy.nearest then
    some (Model.roundRat fmt sign num den)
  else
    some (roundRatGeneralOfDenNeZero fmt policy entropy sign num den hden)

/--
Round an exact signed dyadic with the independent rational policy algorithm.

It never dispatches to the directed dyadic rounders. It serves the policies outside the directed
dispatch, and `Rounding.Policy.Agreement` compares it with `Internal.Directed.roundDyadic`.
-/
def roundDyadicGeneral (fmt : FloatFormat) (policy : QuantizationPolicy) (entropy : Nat)
    (value : Numerics.Dyadic) : Model fmt :=
  match value.exponent with
  | .ofNat shift =>
      roundRatGeneralOfDenNeZero fmt policy entropy value.negative
        (Nat.shiftLeft value.significand shift) 1 (by decide)
  | .negSucc shift =>
      roundRatGeneralOfDenNeZero fmt policy entropy value.negative value.significand
        (Nat.shiftLeft 1 (shift + 1)) (by simp)

/--
Round an exact signed dyadic into a policy-aware format.

The six `IEEERoundingMode` directions with native overflow and gradual underflow use the dedicated
dyadic rounders of `Internal.Directed.roundDyadic`. Other policies use `roundDyadicGeneral`,
including stochastic, saturating, and flush-to-zero policies.
-/
@[inline] def roundDyadic (fmt : FloatFormat) (policy : QuantizationPolicy) (entropy : Nat)
    (value : Numerics.Dyadic) : Model fmt :=
  match policyIEEERoundingMode? policy with
  | some mode => Internal.Directed.roundDyadic fmt mode value
  | none => roundDyadicGeneral fmt policy entropy value

/-- Quantize a finite source value. NaN and infinity give `none` and need a cast policy. -/
def castFinite? (src dst : FloatFormat) (policy : QuantizationPolicy) (entropy : Nat)
    (x : Model src) : Option (Model dst) :=
  (Model.toDyadic? x).map (roundDyadic dst policy entropy)

end Policy

end FloatLib.Floats.Formats.BinaryInterchange.Model
