/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.DecimalInterchange
public meta import FloatLib.Floats.Formats.DecimalInterchange

/-!
# Decimal operations at quantum exponents of magnitude `2 ^ 33`

Lean stops at a power of ten with an exponent of `2 ^ 32` or more. Compiled quantization of
`c * 10 ^ q` to the quantum exponent `r` forms `10 ^ (q - r)`, a power of the difference of the two
exponents, and none for a zero coefficient, so it runs at quanta of any size that differ little.
Integral rounding, the remainder of a zero, the classification and the payload that a datum names
need no power of the size of a quantum exponent, and the rounding of arithmetic needs none of the
size of the least quantum exponent of the format. `cases` holds every case once, checked by
compiled evaluation when this module is elaborated.
-/

@[expose] public section

namespace FloatLibTests.Conformance.Formats.DecimalExponents

open FloatLib.Floats.Formats.DecimalInterchange
open Arithmetic

/-- A positive finite datum. -/
def pos (coefficient : Nat) (quantum : Int) : Datum := .finite false coefficient quantum

/-- A negative finite datum. -/
def neg (coefficient : Nat) (quantum : Int) : Datum := .finite true coefficient quantum

/-- A layout with a 32-bit exponent field: four digits at the quantum exponents `0` to
`3 × 2 ^ 32 - 1`. -/
def highQuanta : Format := { declets := 1, exponentBits := 32, bias := 0 }

/-- The same field with the quantum exponents `-2 ^ 33` to `2 ^ 32 - 1`. -/
def lowQuanta : Format := { declets := 1, exponentBits := 32, bias := 2 ^ 33 }

/-- Operations whose result needs no power of ten of the size of a quantum exponent: a name and
whether the case holds, at quantum exponents beyond the largest power that Lean forms. -/
def cases : List (String × Bool) :=
  [ ("quantize 0E8589934592 to 1 is 0",
      quantize highQuanta .nearest (pos 0 (2 ^ 33)) (pos 1 0) == { value := pos 0 0 }),
    ("quantize 1234E8589934592 to a quantum ten times as large",
      quantize highQuanta .nearest (pos 1234 (2 ^ 33)) (pos 1 (2 ^ 33 + 1)) ==
        { value := pos 123 (2 ^ 33 + 1), status := { inexact := true } }),
    ("roundToIntegralExact keeps 12E8589934592",
      roundToIntegralExact highQuanta .nearest (pos 12 (2 ^ 33)) == { value := pos 12 (2 ^ 33) }),
    ("roundToIntegral keeps -0E8589934592",
      roundToIntegral highQuanta .nearest (neg 0 (2 ^ 33)) == { value := neg 0 (2 ^ 33) }),
    ("remainder of 0E8589934592 by 1 is 0",
      remainder highQuanta (pos 0 (2 ^ 33)) (pos 1 0) == { value := pos 0 0 }),
    ("0E8589934592 is not normal", !(pos 0 (2 ^ 33)).isNormal highQuanta),
    ("1E8589934592 is normal", (pos 1 (2 ^ 33)).isNormal highQuanta &&
      (pos 1 (2 ^ 33)).classify highQuanta == .positiveNormal),
    ("999E-8589934592 is subnormal and 1000E-8589934592 is normal",
      (pos 999 (-2 ^ 33)).isSubnormal lowQuanta && !(pos 1000 (-2 ^ 33)).isSubnormal lowQuanta),
    ("1.0 + 2 is 3.0 above a least quantum exponent of -8589934592",
      add lowQuanta .nearest (pos 10 (-1)) (pos 2 0) == { value := pos 30 (-1) }),
    ("1 / 3 rounds there",
      div lowQuanta .nearest (pos 1 0) (pos 3 0) ==
        { value := pos 3333 (-4), status := { inexact := true } }),
    ("0E8589934592 and 0E-8589934592 name the payload 0",
      (pos 0 (2 ^ 33)).setPayload highQuanta == .nan false false 0 &&
        (pos 0 (-2 ^ 33)).setPayloadSignaling lowQuanta == .nan false true 0),
    ("1E8589934592 and 1000E-8589934592 name no payload",
      (pos 1 (2 ^ 33)).setPayload highQuanta == pos 0 0 &&
        (pos 1000 (-2 ^ 33)).setPayloadSignaling lowQuanta == pos 0 0) ]

/-- The names of the cases that fail. -/
def failing : List String :=
  cases.filterMap fun (name, holds) => if holds then none else some name

#eval show IO Unit from do
  unless failing.isEmpty do
    throw (IO.userError s!"decimal cases at large quantum exponents that fail: {failing}")

end FloatLibTests.Conformance.Formats.DecimalExponents
