/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.Posit.Rounding.Direct.Runtime
public import FloatLib.Floats.Formats.Posit.Rounding.Prefix.Runtime
import Batteries.Tactic.Alias

/-!
# Executable direct posit square-root packing

An exact dyadic can have a square root that isn't dyadic. This kernel scales the source by an even
power of two, takes its integer square root, and jams the exact square remainder into the low bit
of a prefix long enough for the destination format. Then the ordinary direct Posit packer does the
whole guard/sticky rounding step.

It works at every width, and `Direct.Proof` proves that it equals exact square-root rounding.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.Posit.Model.DirectDyadicSquareRoot

open FloatLib.Numerics
open FloatLib.Floats.Formats.Posit.Model.StickyPrefix

/--
Number of generated square-root fraction bits.

A Posit has `payloadBits` bits below its sign. Generating the root to that precision leaves enough
exponent and fraction stream for every possible guard bit, and the jammed low bit records whether
the exact root has any later nonzero digit.
-/
@[inline] alias prefixPrecision := Format.payloadBits

/-- Parity of the source dyadic exponent, represented as zero or one. -/
@[inline] def exponentParity
    (radicand : FloatLib.Numerics.Dyadic) : Nat :=
  (radicand.exponent.emod 2).toNat

/-- Integer radicand whose square root carries `precision` generated fraction bits. -/
@[inline] def scaledRadicand
    (precision : Nat) (radicand : FloatLib.Numerics.Dyadic) : Nat :=
  Nat.shiftLeft radicand.significand
    (exponentParity radicand + 2 * precision)

/-- Truncated integer square root at the requested fractional precision. -/
@[inline] def truncatedRoot
    (precision : Nat) (radicand : FloatLib.Numerics.Dyadic) : Nat :=
  Nat.sqrt (scaledRadicand precision radicand)

/-- Exact square remainder left by the truncated integer root. -/
@[inline] def squareRemainder
    (precision : Nat) (radicand : FloatLib.Numerics.Dyadic) : Nat :=
  let scaled := scaledRadicand precision radicand
  let root := Nat.sqrt scaled
  scaled - root * root

/--
Generate a normalized square-root prefix at a given fractional precision.

Writing the source exponent as `2q + r`, where `r` is zero or one, reduces the operation to an
integer square root of `significand * 2^(r + 2 * precision)`. The Euclidean square remainder
determines whether the exact root continues beyond the generated prefix.
-/
@[inline] def prefixAtPrecision
    (precision : Nat) (radicand : FloatLib.Numerics.Dyadic) :
    FloatLib.Numerics.Dyadic :=
  { negative := false
    significand :=
      jamRemainder
        (truncatedRoot precision radicand)
        (squareRemainder precision radicand)
    exponent :=
      radicand.exponent.ediv 2 - Int.ofNat precision }

/--
Generate the destination-width normalized square-root prefix.

The policy depends on representable precision alone. No named storage backend or special format
width enters into it.
-/
@[inline] def rootPrefix
    (format : Format) (radicand : FloatLib.Numerics.Dyadic) :
    FloatLib.Numerics.Dyadic :=
  prefixAtPrecision (prefixPrecision format) radicand

/--
Round a nonnegative square root in one pass from its normalized prefix and exact sticky bit.

Integer square-root and remainder calculations give the prefix, and the shared guard/sticky packer
selects the final code. Zero or negative inputs return zero.
-/
@[inline] def roundCode
    (format : Format) (radicand : FloatLib.Numerics.Dyadic) : Nat :=
  if radicand.significand == 0 || radicand.negative then
    0
  else
    DirectDyadicPacking.roundPositiveCode format
      (rootPrefix format radicand)

/-- Pack the code selected by direct prefix square-root rounding. -/
@[inline] def round
    (format : Format) (radicand : FloatLib.Numerics.Dyadic) : Model format :=
  Model.packWith format (DirectDyadicSquareRoot.roundCode format) radicand


end FloatLib.Floats.Formats.Posit.Model.DirectDyadicSquareRoot
