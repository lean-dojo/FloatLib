/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.P3109.Runtime
public import FloatLib.Numerics.Exact.Dyadic.Comparison.Runtime
public import FloatLib.Numerics.Quantization.Deterministic

/-!
# P3109 projection

P3109 projection has three steps, and the order matters:

1. round finite dyadics to the descriptor's precision, preserve infinities, and map exceptions
   to NaN
2. apply the selected saturation rule at the descriptor's finite endpoints
3. encode the resulting datum

In `binary8p4se` with nearest-even rounding and no saturation request, 232 rounds to 224 and stays
finite, while 233 rounds to 240, which has no finite encoding, and comes out as positive infinity.
This module follows that order. All integer widths, exponent bounds, and special codes come from
`Format`, with no named-width branches or host floating-point conversions.

The stochastic modes receive a caller-supplied `BitVec`, and its width enforces the random-word
range.

## Reference

* IEEE Working Group P3109, *Interim Report on Arithmetic Formats for Machine Learning*,
  version 4.1 (14 September 2026), Sections 4.7.3–4.7.6, repository revision `2d45cf2`,
  <https://github.com/P3109/Public/tree/2d45cf2fe0314d32251f5439d9d3ed078f93fbb9>.
  This is an unapproved draft.
-/

@[expose] public section

open FloatLib.Numerics

namespace FloatLib.Floats.Formats.P3109

/-- Exact random bits supplied to one P3109 stochastic-rounding decision.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§4.7.4.
-/
structure RandomBits where
  /-- Number of random bits (`N` in the report). -/
  width : Nat
  /-- Unsigned random integer `R`, with `0 ≤ R < 2^N` by its type. -/
  bits : BitVec width
  deriving Repr

namespace RandomBits

/-- Construct a supplied random word from the low `width` bits of a natural number. -/
@[inline] def ofNat (width value : Nat) : RandomBits :=
  { width, bits := BitVec.ofNat width value }

/-- Read the supplied random bits as an unsigned natural number. -/
@[inline] def toNat (random : RandomBits) : Nat :=
  random.bits.toNat

end RandomBits

/--
Rounding modes defined by P3109 Section 4.7.4.

The five modes shared with IEEE 754 use the names of the binary `IEEERoundingMode`. The report's
names are TowardZero, TowardPositive, TowardNegative, NearestTiesToAway, and NearestTiesToEven.
-/
inductive RoundingMode where
  /-- TowardZero: the neighbour of smaller magnitude. -/
  | towardZero
  /-- TowardPositive: the neighbour toward positive infinity. -/
  | up
  /-- TowardNegative: the neighbour toward negative infinity. -/
  | down
  /-- NearestTiesToAway: the nearer neighbour, ties to the larger magnitude. -/
  | nearestAway
  /--
  NearestTiesToEven: the nearer neighbour at the descriptor's precision. A tie goes to the
  neighbour that the `CodeIsEven` test of Section 4.7.4 calls even (`lowerCodeIsEven`). The test
  belongs to the rounding to precision, before saturation and encoding, so it also applies to
  neighbours with no finite code: in `binary8p4se` the tie 248 lies between 240 and 256, and
  neither has one.
  -/
  | nearest
  /-- ToOdd: an inexact value takes the neighbour at the descriptor's precision that the
  `CodeIsEven` test of Section 4.7.4 calls odd, before saturation and encoding. -/
  | toOdd
  /-- StochasticA: round away when the scaled fraction plus `random` reaches `2^N`. -/
  | stochasticA (random : RandomBits)
  /-- StochasticB: as `stochasticA` with one more fraction bit and an offset of one half. -/
  | stochasticB (random : RandomBits)
  /-- StochasticC: as `stochasticA` with the scaled fraction rounded to nearest-even. -/
  | stochasticC (random : RandomBits)
  deriving Repr

/-- Saturation modes defined by P3109 Section 4.7.5. -/
inductive SaturationMode where
  /-- SatFinite: clamp every out-of-range result, including infinities, to a finite endpoint. -/
  | finite
  /-- SatPropagate: clamp finite overflow but keep an infinity the format can represent. -/
  | propagate
  /--
  SatNone: overflow to infinity, or to NaN where the format has no infinity. A directed mode that
  rounds toward the finite range still returns its endpoint.
  -/
  | none
  deriving DecidableEq, Repr

/--
Complete policy of one P3109 projection.

The default `{}` is nearest-even rounding with no saturation request. Executable operations take
the two fields as their `mode` and `saturation` options. This record is the conversion context of
P3109 destinations and the parameter of the specification functions such as `projectValue`.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§4.7.3–4.7.5.
-/
structure ProjectionPolicy where
  /-- Rule used when precision rounding discards nonzero low bits. -/
  rounding : RoundingMode := .nearest
  /-- Rule used after rounding produces a value outside the target datum set. -/
  saturation : SaturationMode := .none
  deriving Repr

namespace Format

/-- Largest finite positive code point for this descriptor. -/
@[inline] def maxFiniteBits (format : Format) : Nat :=
  match format.domain with
  | .finite => format.positiveInfinityBits
  | .extended => format.positiveInfinityBits - 1

/-- Exact largest finite value in this descriptor. -/
@[inline] def maxFinite (format : Format) : Numerics.Dyadic :=
  format.decodePositiveFinite format.maxFiniteBits

/-- Exact smallest finite value in this descriptor. -/
@[inline] def minFinite (format : Format) : Numerics.Dyadic :=
  match format.signedness with
  | .signed => format.maxFinite.neg
  | .unsigned => .zero

/--
Whether the lower candidate of the rounding to precision is even by the `CodeIsEven` test of
Section 4.7.4. The test reads the candidate at the descriptor's precision, before saturation and
encoding, so the candidate need not have a finite code.

For `P > 1` it is the parity of the significand. The `P = 1` branch is the special rule of
Section 4.7.4: zero is even, and a nonzero candidate is even if and only if `Q + B` is even.
-/
@[inline] def lowerCodeIsEven (format : Format)
    (quantumExponent : Int) (lowerSignificand : Nat) : Bool :=
  if 1 < format.precision then
    lowerSignificand % 2 == 0
  else if lowerSignificand == 0 then
    true
  else
    decide ((quantumExponent + Int.ofNat format.exponentBias) % 2 = 0)

namespace Internal

/-- Floor of `(remainder / 2^discardedBits) * 2^outputBits`. -/
@[inline] def scaleFractionFloor
    (remainder discardedBits outputBits : Nat) : Nat :=
  if discardedBits ≤ outputBits then
    Nat.shiftLeft remainder (outputBits - discardedBits)
  else
    Nat.shiftRight remainder (discardedBits - outputBits)

/-- Nearest-even integer to `(remainder / 2^discardedBits) * 2^outputBits`. -/
@[inline] def scaleFractionNearestEven
    (remainder discardedBits outputBits : Nat) : Nat :=
  if discardedBits ≤ outputBits then
    Nat.shiftLeft remainder (outputBits - discardedBits)
  else
    Numerics.roundShiftRightEven remainder (discardedBits - outputBits)

/--
Decide whether precision rounding selects the integer above the floor candidate.

`remainder` is the value of the `discardedBits` bits that rounding removes, so it is below
`2^discardedBits`. Half a quantum is then the top discarded bit: the nearest modes read that bit
and test the bits below it, and never build `2^(discardedBits - 1)`. The cost depends on the size
of `remainder` and of the random word, not on how far below the quantum the input lies.
-/
@[inline] def roundAway (format : Format) (mode : RoundingMode)
    (negative : Bool) (quantumExponent : Int) (lower remainder discardedBits : Nat) : Bool :=
  if remainder == 0 then
    false
  else
    -- `half` is `2^(discardedBits - 1) ≤ remainder`, and `aboveHalf` the strict inequality.
    let half := remainder.testBit (discardedBits - 1)
    let aboveHalf := half && Numerics.shiftRightRemainder remainder (discardedBits - 1) != 0
    match mode with
    | .towardZero => false
    | .up => !negative
    | .down => negative
    | .nearestAway => half
    | .nearest => aboveHalf || (half && !format.lowerCodeIsEven quantumExponent lower)
    | .toOdd => format.lowerCodeIsEven quantumExponent lower
    | .stochasticA random =>
        let scaled :=
          scaleFractionFloor remainder discardedBits random.width
        decide (2 ^ random.width ≤ scaled + random.toNat)
    | .stochasticB random =>
        let scaled :=
          scaleFractionFloor remainder discardedBits (random.width + 1)
        decide (2 ^ (random.width + 1) ≤ scaled + (2 * random.toNat + 1))
    | .stochasticC random =>
        let scaled :=
          scaleFractionNearestEven remainder discardedBits random.width
        decide (2 ^ random.width ≤ scaled + random.toNat)

end Internal

/--
Round one exact finite dyadic to P3109 precision before saturation.

The quantum is
`max(floor(log2 |X|), 1 - B) - P + 1`, so the same implementation handles normals,
subnormals, `P = 1`, and arbitrary descriptor widths. The work grows with the size of the
significand and not with the exponent, so an input far below the least subnormal costs no more than
one next to it.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§4.7.4.
-/
@[inline] def roundFiniteToPrecision
    (format : Format) (mode : RoundingMode)
    (value : Numerics.Dyadic) : Numerics.Dyadic :=
  if value.significand == 0 then
    .zero
  else
    let leadingExponent :=
      Int.ofNat value.significand.log2 + value.exponent
    let quantumExponent :=
      max leadingExponent format.minimumNormalExponent -
        Int.ofNat format.precision + 1
    match value.exponent - quantumExponent with
    | .ofNat shift =>
        {
          negative := value.negative
          significand := Nat.shiftLeft value.significand shift
          exponent := quantumExponent
        }
    | .negSucc shift =>
        let discardedBits := shift + 1
        let lower := Nat.shiftRight value.significand discardedBits
        let remainder :=
          Numerics.shiftRightRemainder value.significand discardedBits
        let rounded :=
          if Internal.roundAway format mode value.negative quantumExponent
              lower remainder discardedBits then
            lower + 1
          else
            lower
        if rounded == 0 then
          .zero
        else
          {
            negative := value.negative
            significand := rounded
            exponent := quantumExponent
          }

/-- Apply P3109 precision rounding while preserving infinities and mapping exceptions to NaN.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§4.7.4.
-/
@[inline] def roundToPrecision
    (format : Format) (mode : RoundingMode)
    (value : NumericalValue Numerics.Dyadic) :
    NumericalValue Numerics.Dyadic :=
  match value with
  | .finite finite => .finite (format.roundFiniteToPrecision mode finite)
  | .infinity negative => .infinity negative
  | .exceptional _ => .exceptional (.nan)

namespace Internal

/-- Saturate a rounded value below the finite range. -/
@[inline] def saturateBelow
    (format : Format) (mode : SaturationMode) (rounding : RoundingMode) :
    NumericalValue Numerics.Dyadic :=
  match mode with
  | .finite | .propagate => .finite format.minFinite
  | .none =>
      match rounding with
      | .towardZero | .up => .finite format.minFinite
      | _ =>
          match format.signedness, format.domain with
          | .signed, .extended => .infinity true
          | .unsigned, .extended => .exceptional (.nan)
          | _, .finite => .exceptional (.nan)

/-- Saturate a rounded value above the finite range. -/
@[inline] def saturateAbove
    (format : Format) (mode : SaturationMode) (rounding : RoundingMode) :
    NumericalValue Numerics.Dyadic :=
  match mode with
  | .finite | .propagate => .finite format.maxFinite
  | .none =>
      match rounding with
      | .towardZero | .down => .finite format.maxFinite
      | _ =>
          match format.domain with
          | .extended => .infinity false
          | .finite => .exceptional (.nan)

end Internal

/-- Apply P3109 Section 4.7.5 to a value that has already been rounded to precision. -/
@[inline] def saturate
    (format : Format) (mode : SaturationMode) (rounding : RoundingMode)
    (value : NumericalValue Numerics.Dyadic) :
    NumericalValue Numerics.Dyadic :=
  match value with
  | .exceptional _ => .exceptional (.nan)
  | .infinity false =>
      match mode, format.domain with
      | .finite, _ => .finite format.maxFinite
      | .propagate, .extended | .none, .extended => .infinity false
      | .propagate, .finite => .finite format.maxFinite
      | .none, .finite => .exceptional (.nan)
  | .infinity true =>
      match mode, format.signedness, format.domain with
      | .finite, _, _ => .finite format.minFinite
      | .propagate, .signed, .extended => .infinity true
      | .propagate, _, _ => .finite format.minFinite
      | .none, .signed, .extended => .infinity true
      | .none, .unsigned, .extended | .none, _, .finite =>
          .exceptional (.nan)
  | .finite finite =>
      if finite.negative then
        if Numerics.Dyadic.Internal.compareScalable
            finite format.minFinite == .lt then
          Internal.saturateBelow format mode rounding
        else
          .finite finite
      else if Numerics.Dyadic.Internal.compareScalable
          format.maxFinite finite == .lt then
        Internal.saturateAbove format mode rounding
      else
        .finite finite

/--
Mathematical result of P3109 projection before encoding: precision rounding, then saturation.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§4.7.4.
-/
@[inline] def projectValue
    (format : Format) (policy : ProjectionPolicy)
    (value : NumericalValue Numerics.Dyadic) :
    NumericalValue Numerics.Dyadic :=
  format.saturate policy.saturation policy.rounding
    (format.roundToPrecision policy.rounding value)

namespace Internal

/--
Encode a positive finite datum.

The caller supplies a value already rounded to precision and inside the finite range. This is the
integer form of Section 4.7.6 and does not enumerate the codebook.
-/
@[inline] def encodePositiveFinite
    (format : Format) (value : Numerics.Dyadic) : Nat :=
  if value.significand == 0 then
    0
  else
    let exponent :=
      max (Int.ofNat value.significand.log2 + value.exponent)
        format.minimumNormalExponent
    let scale :=
      value.exponent - exponent + Int.ofNat format.trailingBits
    let significand :=
      match scale with
      | .ofNat shift => Nat.shiftLeft value.significand shift
      | .negSucc shift => Nat.shiftRight value.significand (shift + 1)
    let trailingUnit := 2 ^ format.trailingBits
    let trailing := significand % trailingUnit
    if significand < trailingUnit then
      trailing
    else
      trailing +
        Int.toNat (exponent + Int.ofNat format.exponentBias) * trailingUnit

/-- Encode a value known to be in this descriptor's datum set. -/
@[inline] def encodeDatumNat
    (format : Format) (value : NumericalValue Numerics.Dyadic) : Nat :=
  match value with
  | .exceptional _ => format.nanBits
  | .infinity false => format.positiveInfinityBits
  | .infinity true => format.negativeInfinityBits
  | .finite finite =>
      if finite.significand == 0 then
        0
      else
        let magnitude :=
          encodePositiveFinite format { finite with negative := false }
        if finite.negative then format.signBoundary + magnitude else magnitude

end Internal

/--
P3109 equality of datum meanings.

Finite values are equal numerically, infinity signs must match, and every NaN payload denotes the
format's single NaN datum. Other exceptional categories are not P3109 datums.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§4.7.2–4.7.6.
-/
def SameDatum :
    NumericalValue Numerics.Dyadic →
      NumericalValue Numerics.Dyadic → Prop
  | .finite left, .finite right => left.toRat = right.toRat
  | .infinity left, .infinity right => left = right
  | .exceptional (.nan ..), .exceptional (.nan ..) => True
  | _, _ => False

/--
Executable equality of P3109 datum meanings.

Finite dyadics are compared numerically, so harmless differences in significand normalization do
not make a representable value fail the checked encoder. P3109 has one NaN, so its optional
payload is not semantically observable here.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§4.7.2 and 4.7.6.
-/
@[inline] def datumEqual :
  NumericalValue Numerics.Dyadic →
      NumericalValue Numerics.Dyadic → Bool
  | .finite left, .finite right =>
      Numerics.Dyadic.Internal.compareScalable left right == .eq
  | .infinity left, .infinity right => left == right
  | .exceptional (.nan ..), .exceptional (.nan ..) => true
  | _, _ => false

/--
Encode a value only when it belongs to this descriptor's datum set.

There is no rounding or saturation. The operation computes the P3109 code, decodes it, and
accepts the code only when the decoded datum has the same P3109 numerical meaning as `value`
(`SameDatum`).

Reference: P3109 Interim Report v4.1 (unapproved draft), §§4.7.2–4.7.6.
-/
@[inline] def encode?
    (format : Format) (value : NumericalValue Numerics.Dyadic) :
    Option (BitVec format.bitWidth) :=
  let candidate :=
    BitVec.ofNat format.bitWidth (Internal.encodeDatumNat format value)
  if datumEqual (format.decode candidate) value then
    some candidate
  else
    none

/-- Project one exact closed value and return its descriptor-width code. -/
@[inline] def projectCode
    (format : Format) (policy : ProjectionPolicy)
    (value : NumericalValue Numerics.Dyadic) : BitVec format.bitWidth :=
  BitVec.ofNat format.bitWidth
    (Internal.encodeDatumNat format (format.projectValue policy value))

end Format
end FloatLib.Floats.Formats.P3109

namespace FloatLib.Floats.ExecFloat.P3109

variable {format : Formats.P3109.Format}

/--
Project an exact finite, infinite, or NaN value into a P3109 descriptor.

The operation rounds once to P3109 precision in `mode`, applies `saturation`, and encodes the
result, never going through IEEE 754 or a host float.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§4.7.4.
-/
@[inline] def project
    (value : NumericalValue Numerics.Dyadic)
    (mode : Formats.P3109.RoundingMode := .nearest)
    (saturation : Formats.P3109.SaturationMode := .none) :
    ExecFloat.P3109 format :=
  ExecFloat.Codebook.ofCode (format.projectCode { rounding := mode, saturation } value)

/-- Project one exact finite dyadic into a P3109 descriptor, with the options of `project`.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§4.7.2–4.7.6.
-/
@[inline] def ofDyadic
    (value : Numerics.Dyadic)
    (mode : Formats.P3109.RoundingMode := .nearest)
    (saturation : Formats.P3109.SaturationMode := .none) :
    ExecFloat.P3109 format :=
  project (.finite value) mode saturation

/-- Encode an already representable P3109 datum without rounding it.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§4.7.6. -/
@[inline] def encode?
    (value : NumericalValue Numerics.Dyadic) :
    Option (ExecFloat.P3109 format) :=
  (format.encode? value).map ExecFloat.Codebook.ofCode

end FloatLib.Floats.ExecFloat.P3109

namespace FloatLib.Floats.Formats.P3109.SaturationMode

/-- Reconstruct a `SaturationMode` constructor from its constructor index. -/
add_decl_doc ofNat_ctorIdx

end FloatLib.Floats.Formats.P3109.SaturationMode
