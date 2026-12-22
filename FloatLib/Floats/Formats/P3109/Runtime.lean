/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.Codebook.Configured.Runtime
public import FloatLib.Numerics.Exact.Dyadic.Basic

/-!
# P3109 formats

A P3109 descriptor has the four parameters of the interim report: bit width, precision,
signedness, and finite or extended domain. `binary8p4se`, for one, is eight bits, precision four,
signed, extended. Every valid descriptor produces an exact-width codebook and an `ExecFloat`
carrier.

This module covers representation and exact decoding, and the arithmetic and projection modules
supply operations and rounding policies.

Once the fields are extracted, the finite magnitude formula is ordinary binary scientific
notation. Classification is different. P3109 unsigned formats omit the sign bit, and signed
formats use the midpoint code for their single NaN and mirror finite magnitudes across the upper
half of the code space, so in `binary8p4se` code `0x80` is NaN and `0x81` is the negative of
`0x01`. P3109 also admits field widths that `BinaryInterchange.FloatFormat` excludes, so it needs
its own field classification.

## Reference

* IEEE Working Group P3109, *Interim Report on Arithmetic Formats for Machine Learning*,
  version 4.1 (14 September 2026), Sections 3.1 and 4.7.2, repository revision `2d45cf2`,
  <https://github.com/P3109/Public/tree/2d45cf2fe0314d32251f5439d9d3ed078f93fbb9>.
  This is an unapproved draft. `tests/EXTERNAL.md` records the comparisons with v4.1, and
  `tests/oracles/format-standards.sh` compares the decoder with the published value tables.
-/

@[expose] public section

open FloatLib.Numerics

namespace FloatLib.Floats.Formats.P3109

/-- Whether a P3109 format represents negative finite values.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§3.1 and 4.7.2.
-/
inductive Signedness where
  /-- The format has negative values. -/
  | signed
  /-- The format has no negative values. -/
  | unsigned
  deriving DecidableEq, Repr

/-- Whether a P3109 format represents infinities as well as finite values and NaN.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§3.1 and 4.7.2.
-/
inductive Domain where
  /-- Finite values and NaN only. -/
  | finite
  /-- Finite values, NaN and the infinities. -/
  | extended
  deriving DecidableEq, Repr

/--
A validated descriptor for the complete four-parameter P3109 format family.

One value of this structure selects a profile, with no separate Lean type or decoder for each
bit width. The proof fields rule out the report's invalid `(K, P, signedness)` combinations, and
only those, before any value can be constructed.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§3.1 and 4.7.2.
-/
structure Format where
  /-- Total number of encoded bits (`K` in the report). -/
  bitWidth : Nat
  /-- Significand precision including the implicit leading bit (`P` in the report). -/
  precision : Nat
  /-- Signed or unsigned datum set. -/
  signedness : Signedness
  /-- Finite or extended datum set. -/
  domain : Domain
  /-- P3109 requires more than two encoded bits.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§3.1 and 4.7.2.
-/
  bitWidth_gt_two : 2 < bitWidth
  /-- P3109 requires positive precision.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§3.1 and 4.7.2.
-/
  precision_pos : 0 < precision
  /-- Signed formats require `P < K`, and unsigned formats allow `P = K`. -/
  precision_bound :
    match signedness with
    | .signed => precision < bitWidth
    | .unsigned => precision ≤ bitWidth
  deriving Repr

namespace Format

/-- Number of stored trailing significand bits, `P - 1`. -/
@[inline] def trailingBits (format : Format) : Nat :=
  format.precision - 1

/--
Width of the biased exponent field.

Unsigned formats gain the bit that a signed format uses to divide positive and negative codes.
-/
@[inline] def exponentBits (format : Format) : Nat :=
  match format.signedness with
  | .signed => format.bitWidth - format.precision
  | .unsigned => format.bitWidth - format.precision + 1

/-- P3109 exponent bias, derived from the exponent-field width.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§3.1 and 4.7.2.
-/
@[inline] def exponentBias (format : Format) : Nat :=
  2 ^ (format.exponentBits - 1)

/-- Smallest leading exponent used by a normal finite value. -/
@[inline] def minimumNormalExponent (format : Format) : Int :=
  1 - Int.ofNat format.exponentBias

/-- Quantum exponent of the smallest positive finite value. -/
@[inline] def minimumQuantumExponent (format : Format) : Int :=
  2 - Int.ofNat format.precision - Int.ofNat format.exponentBias

/-- Number of code points in the format. -/
@[inline] def modulus (format : Format) : Nat :=
  2 ^ format.bitWidth

/-- First code in the negative half of a signed format. -/
@[inline] def signBoundary (format : Format) : Nat :=
  2 ^ (format.bitWidth - 1)

/-- Code point assigned to the format's single NaN. -/
@[inline] def nanBits (format : Format) : Nat :=
  match format.signedness with
  | .signed => format.signBoundary
  | .unsigned => format.modulus - 1

/-- Code point assigned to positive infinity when the domain is extended. -/
@[inline] def positiveInfinityBits (format : Format) : Nat :=
  match format.signedness with
  | .signed => format.signBoundary - 1
  | .unsigned => format.modulus - 2

/-- Code point assigned to negative infinity in a signed extended format. -/
@[inline] def negativeInfinityBits (format : Format) : Nat :=
  format.modulus - 1

/-- Construct a signed P3109 descriptor.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§3.1 and 4.7.2.
-/
@[inline, instance_reducible] def signed
    (bitWidth precision : Nat)
    (domain : Domain)
    (bitWidth_gt_two : 2 < bitWidth := by decide)
    (precision_pos : 0 < precision := by decide)
    (precision_lt_bitWidth : precision < bitWidth := by decide) :
    Format where
  bitWidth := bitWidth
  precision := precision
  signedness := .signed
  domain := domain
  bitWidth_gt_two := bitWidth_gt_two
  precision_pos := precision_pos
  precision_bound := precision_lt_bitWidth

/-- Construct an unsigned P3109 descriptor.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§3.1 and 4.7.2.
-/
@[inline, instance_reducible] def unsigned
    (bitWidth precision : Nat)
    (domain : Domain)
    (bitWidth_gt_two : 2 < bitWidth := by decide)
    (precision_pos : 0 < precision := by decide)
    (precision_le_bitWidth : precision ≤ bitWidth := by decide) :
    Format where
  bitWidth := bitWidth
  precision := precision
  signedness := .unsigned
  domain := domain
  bitWidth_gt_two := bitWidth_gt_two
  precision_pos := precision_pos
  precision_bound := precision_le_bitWidth

/--
Validate parameters supplied at runtime and construct the corresponding P3109 descriptor.

Use `signed` or `unsigned` when the parameters are fixed in Lean code and their constraints can
be discharged at elaboration time. This checked constructor is for parsers, generated format
matrices, and other callers whose parameters are ordinary runtime values.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§3.1 and 4.7.2.
-/
@[inline] def ofParameters?
    (bitWidth precision : Nat)
    (signedness : Signedness)
    (domain : Domain) :
    Option Format :=
  if hwidth : 2 < bitWidth then
    if hprecision : 0 < precision then
      match signedness with
      | .signed =>
          if hbound : precision < bitWidth then
            some (signed bitWidth precision domain hwidth hprecision hbound)
          else
            none
      | .unsigned =>
          if hbound : precision ≤ bitWidth then
            some (unsigned bitWidth precision domain hwidth hprecision hbound)
          else
            none
    else
      none
  else
    none

/-- The report's Binary8p3se: eight bits, precision three, signed, extended with infinities. -/
@[inline, instance_reducible] def binary8p3se : Format := signed 8 3 .extended

/-- The report's Binary8p4se: eight bits, precision four, signed, extended with infinities. -/
@[inline, instance_reducible] def binary8p4se : Format := signed 8 4 .extended

/--
Exact positive finite value decoded from one in-range magnitude.

Row zero is subnormal and uses the stored trailing bits as its significand. Every other row
prepends the implicit leading bit and subtracts the descriptor's exponent bias. Exceptional-code
classification and negative mirroring happen in `decodeNat`, outside this shared mathematical
formula.
-/
@[inline] def decodePositiveFinite (format : Format) (bits : Nat) : Numerics.Dyadic :=
  if bits = 0 then
    .zero
  else
    let trailingUnit := 2 ^ format.trailingBits
    let trailing := bits % trailingUnit
    let biasedExponent := bits / trailingUnit
    if biasedExponent = 0 then
      {
        negative := false
        significand := trailing
        exponent := format.minimumQuantumExponent
      }
    else
      {
        negative := false
        significand := trailingUnit + trailing
        exponent :=
          Int.ofNat biasedExponent - Int.ofNat format.exponentBias +
            1 - Int.ofNat format.precision
      }

/-- Exponent of the gap after a positive code; zero uses the minimum quantum (§4.7.2). -/
@[inline] def decodeQuantum (format : Format) (bits : Nat) : Int :=
  if bits = 0 then format.minimumQuantumExponent
  else (format.decodePositiveFinite bits).exponent

/--
Decode an in-range natural-number code point according to P3109 Section 4.7.2.

Callers with arbitrary natural numbers should first construct a `BitVec format.bitWidth`, as the
public `decode` and `ExecFloat.P3109.ofNatBits` functions do.
-/
@[inline] def decodeNat (format : Format) (bits : Nat) :
    NumericalValue Numerics.Dyadic :=
  match format.signedness, format.domain with
  | .signed, .finite =>
      if bits = format.signBoundary then
        .exceptional (.nan)
      else if format.signBoundary < bits then
        .finite (format.decodePositiveFinite (bits - format.signBoundary)).neg
      else
        .finite (format.decodePositiveFinite bits)
  | .signed, .extended =>
      if bits = format.signBoundary then
        .exceptional (.nan)
      else if bits = format.positiveInfinityBits then
        .infinity false
      else if bits = format.negativeInfinityBits then
        .infinity true
      else if format.signBoundary < bits then
        .finite (format.decodePositiveFinite (bits - format.signBoundary)).neg
      else
        .finite (format.decodePositiveFinite bits)
  | .unsigned, .finite =>
      if bits = format.nanBits then
        .exceptional (.nan)
      else
        .finite (format.decodePositiveFinite bits)
  | .unsigned, .extended =>
      if bits = format.nanBits then
        .exceptional (.nan)
      else if bits = format.positiveInfinityBits then
        .infinity false
      else
        .finite (format.decodePositiveFinite bits)

/-- Exact P3109 denotation of one width-bounded code point.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§3.1 and 4.7.2.
-/
@[inline] def decode (format : Format) (code : BitVec format.bitWidth) :
    NumericalValue Numerics.Dyadic :=
  format.decodeNat code.toNat

/--
Complete codebook induced by a P3109 descriptor.

The definition is irreducible. `#eval` fully reduces the type of a value while it looks for a
`ToExpr` instance, and unfolding this codebook would expand the whole decoder of a concrete
descriptor and exhaust the recursion limit. Proofs use `codebook_denote`, or unfold it with
`unfold Format.codebook`. Compiled code still inlines it, so a decode reads no codebook record.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§3.1 and 4.7.2.
-/
@[inline, irreducible] def codebook (format : Format) :
    Formats.Codebook format.bitWidth Numerics.Dyadic where
  denote := format.decode

/-- P3109 as a family-independent exact numerical system.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§3.1 and 4.7.2.
-/
def numericalSystem (format : Format) : NumericalSystem :=
  format.codebook.numericalSystem

end Format
end FloatLib.Floats.Formats.P3109

namespace FloatLib.Floats.ExecFloat

/--
Executable exact-width carrier for any valid P3109 descriptor.

Generic exact-expression operations can use this type as a destination through its conversion
capability.
-/
abbrev P3109 (format : Formats.P3109.Format) :=
  ExecFloat.Codebook format.codebook

namespace P3109

variable {format : Formats.P3109.Format}

/-- Construct P3109's unique zero without exposing its stored word.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§3.1 and 4.7.2.
-/
@[inline] def zero : ExecFloat.P3109 format :=
  ExecFloat.Codebook.ofNatBits 0

/-- Construct P3109's sole NaN without exposing its descriptor-dependent code point.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§3.1 and 4.7.2.
-/
@[inline] def nan : ExecFloat.P3109 format :=
  ExecFloat.Codebook.ofNatBits format.nanBits

/--
Construct positive infinity when the descriptor has an extended domain.

Using this function with a statically finite-only descriptor fails during elaboration.
-/
@[inline] def positiveInfinity
    (_extended : format.domain = .extended := by decide) :
    ExecFloat.P3109 format :=
  ExecFloat.Codebook.ofNatBits format.positiveInfinityBits

/--
Construct negative infinity when the descriptor is both signed and extended.

Using this function with an unsigned or finite-only descriptor fails during elaboration.
-/
@[inline] def negativeInfinity
    (_signed : format.signedness = .signed := by decide)
    (_extended : format.domain = .extended := by decide) :
    ExecFloat.P3109 format :=
  ExecFloat.Codebook.ofNatBits format.negativeInfinityBits

/--
Construct a finite P3109 value from named representation fields.

`biasedExponent` and `trailing` are checked against the descriptor widths. The constructor also
rejects a negative request for an unsigned format and every field combination reserved for NaN or
infinity. It is the structured alternative to `ofNatBits` when an application already has decoded
P3109 fields. It does no numerical rounding.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§3.1 and 4.7.2.
-/
@[inline] def ofFiniteFields? (negative : Bool)
    (biasedExponent trailing : Nat) : Option (ExecFloat.P3109 format) :=
  if negative = true ∧ format.signedness = .unsigned then
    none
  else if biasedExponent < 2 ^ format.exponentBits ∧
      trailing < 2 ^ format.trailingBits then
    let magnitude := biasedExponent * 2 ^ format.trailingBits + trailing
    let bits := if negative then format.signBoundary + magnitude else magnitude
    let value : ExecFloat.P3109 format := ExecFloat.Codebook.ofNatBits bits
    match ExecFloat.Codebook.decode value with
    | .finite _ => some value
    | .infinity _ | .exceptional _ => none
  else
    none

/--
Construct a P3109 value from the low `K` bits of a serialized word.

Prefer the named semantic constructors or `ofFiniteFields?` in ordinary code.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§3.1 and 4.7.2.
-/
@[inline] def ofNatBits (bits : Nat) : ExecFloat.P3109 format :=
  ExecFloat.Codebook.ofNatBits bits

/-- Read a P3109 value as its natural-number code point.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§3.1 and 4.7.2.
-/
@[inline] def toNatBits (value : ExecFloat.P3109 format) : Nat :=
  ExecFloat.Codebook.toNatBits value

/-- Decode a P3109 value to its exact finite, infinity, or NaN semantics.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§3.1 and 4.7.2.
-/
@[inline] def decode (value : ExecFloat.P3109 format) :
    NumericalValue Numerics.Dyadic :=
  ExecFloat.Codebook.decode value

/--
Exact rational value of a finite P3109 value, or `none` for NaN and either infinity, as in
`(.ofRat (3 / 16) : ExecFloat.P3109 .binary8p4se).toRat?`.

Reference: P3109 Interim Report v4.1 (unapproved draft), §§3.1 and 4.7.2.
-/
@[inline] def toRat? (value : ExecFloat.P3109 format) : Option Rat :=
  (decode value).finite?.map Numerics.Dyadic.toRat

end P3109
end FloatLib.Floats.ExecFloat

namespace FloatLib.Floats.Formats.P3109.Domain

/-- Reconstruct a `Domain` constructor from its constructor index. -/
add_decl_doc ofNat_ctorIdx

end FloatLib.Floats.Formats.P3109.Domain

namespace FloatLib.Floats.Formats.P3109.Signedness

/-- Reconstruct a `Signedness` constructor from its constructor index. -/
add_decl_doc ofNat_ctorIdx

end FloatLib.Floats.Formats.P3109.Signedness
