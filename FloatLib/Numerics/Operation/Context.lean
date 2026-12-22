/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import Mathlib.Init -- Standard source linters.

/-!
# Representation-independent operation context

Rounding direction, overflow handling, and the treatment of tiny outputs describe how an exact value
is written into a finite numerical representation. They're operation context and not properties of a
binary bit layout, so they live in the family-independent operation layer.

A concrete format may support only part of this vocabulary. Its quantizer gives each policy a
meaning or rejects unsupported combinations at a higher API layer.

## The two flush-to-zero modes

Both flushing modes first round with gradual underflow and then decide whether to replace the
result by the zero of its sign. They differ in the test.

* `UnderflowMode.flushToZero` reads the delivered encoding: it flushes exactly the subnormal
  results.
* `UnderflowMode.flushTinyAfterRounding` flushes exactly the results that are *tiny after
  rounding* in the sense of IEEE 754-2019 §7.5: rounded to the destination precision with an
  unbounded exponent range, the exact value has magnitude below the smallest normal number. This
  is the result rule of hardware flush-to-zero, such as x86 MXCSR.FTZ and PTX `.ftz`. It uses the
  tininess test of the IEEE underflow exception alone, so an exact tiny result is flushed too,
  while the default IEEE handling raises the underflow flag only for a tiny result that is also
  inexact. The flushing of subnormal operands that `.ftz` also does is a separate input policy of
  the formats.

Every subnormal result is tiny after rounding, so the second mode flushes everything the first
does. It also flushes the values that gradual rounding carries up to the smallest normal number
although their unbounded-exponent rounding stays below it. Write `minNormal` for the smallest
normal magnitude and `step` for the subnormal spacing. Just below `minNormal` the
unbounded-exponent grid has spacing `step / 2`, so under nearest rounding a magnitude in the band
`[minNormal - step / 2, minNormal - step / 4)` rounds to `minNormal` with gradual underflow but to
`minNormal - step / 2` with an unbounded exponent. In that band `flushToZero` delivers `minNormal`
and `flushTinyAfterRounding` delivers zero. A direction that increases the magnitude has the band
`(minNormal - step, minNormal - step / 2]`, and a truncating direction has none.
-/

@[expose] public section

namespace FloatLib.Numerics

/-- Rule used when an exact value lies between adjacent representable values. -/
inductive RoundingMode where
  /-- Take the nearer neighbour, breaking a tie toward an even significand. -/
  | nearest
  /-- Take the nearer neighbour, breaking a tie toward the neighbour of larger magnitude. -/
  | nearestAway
  /-- Take the neighbour of smaller magnitude. -/
  | towardZero
  /-- Take the neighbour toward positive infinity. -/
  | up
  /-- Take the neighbour toward negative infinity. -/
  | down
  /--
  Take the neighbour of larger magnitude whenever the value is not representable. This is GNU
  MPFR's `MPFR_RNDA`, which is not an IEEE 754 rounding-direction attribute.
  -/
  | away
  /-- Randomized rounding driven by entropy supplied to the operation. -/
  | stochastic
  deriving DecidableEq, Repr

/-- Behavior when an exact magnitude lies outside the ordinary finite range. -/
inductive OverflowMode where
  /-- Use the representation's ordinary overflow result. -/
  | native
  /-- Clamp to the nearest finite endpoint. -/
  | saturate
  deriving DecidableEq, Repr

/-- Behavior when a nonzero result lies below the normal range. -/
inductive UnderflowMode where
  /-- Preserve the representation's gradual-underflow values when they exist. -/
  | gradual
  /--
  Replace tiny stored outputs with the representation's zero: a result whose gradually rounded
  encoding is subnormal becomes the zero of its sign.
  -/
  | flushToZero
  /--
  Replace a result that is tiny after rounding (IEEE 754-2019 §7.5) with the zero of its sign,
  whether or not it is exact.

  A result is tiny after rounding when the exact value, rounded to the destination precision with
  an unbounded exponent range, lies below the smallest normal magnitude. This flushes every
  subnormal result and also the band just below the smallest normal number that gradual rounding
  carries up to it; the module documentation gives the band for each direction.
  -/
  | flushTinyAfterRounding
  deriving DecidableEq, Repr

/-- Shared policy for converting an exact scalar to a finite numerical representation. -/
structure QuantizationPolicy where
  /-- Rule used to choose between adjacent representable values. -/
  rounding : RoundingMode := .nearest
  /-- Rule used when the exact magnitude exceeds the finite range. -/
  overflow : OverflowMode := .native
  /-- Rule used for nonzero results below the normal range. -/
  underflow : UnderflowMode := .gradual
  deriving DecidableEq, Repr

namespace QuantizationPolicy

/-- Nearest-even rounding with native overflow and gradual underflow. -/
def nearest : QuantizationPolicy := {}

/-- Nearest-even rounding with saturation and gradual underflow. -/
def saturating : QuantizationPolicy := { overflow := .saturate }

/-- Nearest-even rounding with native overflow and output flush-to-zero. -/
def flushToZero : QuantizationPolicy := { underflow := .flushToZero }

/--
Nearest-even rounding with native overflow, flushing every result that is tiny after rounding.
-/
def flushTinyAfterRounding : QuantizationPolicy := { underflow := .flushTinyAfterRounding }

end QuantizationPolicy
end FloatLib.Numerics

namespace FloatLib.Numerics.OverflowMode

/-- Reconstruct a `OverflowMode` constructor from its constructor index. -/
add_decl_doc ofNat_ctorIdx

end FloatLib.Numerics.OverflowMode

namespace FloatLib.Numerics.RoundingMode

/-- Reconstruct a `RoundingMode` constructor from its constructor index. -/
add_decl_doc ofNat_ctorIdx

end FloatLib.Numerics.RoundingMode

namespace FloatLib.Numerics.UnderflowMode

/-- Reconstruct a `UnderflowMode` constructor from its constructor index. -/
add_decl_doc ofNat_ctorIdx

end FloatLib.Numerics.UnderflowMode
