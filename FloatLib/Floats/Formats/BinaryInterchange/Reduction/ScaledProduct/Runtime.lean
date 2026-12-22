/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Reduction.Runtime -- shake: keep (public reexport)

/-!
# Scaled products

IEEE 754-2019 §9.4 recommends three reductions that deliver a product together with a scale
factor, so that a long product neither overflows nor underflows on the way: `scaledProd`,
`scaledProdSum` and `scaledProdDiff`. The clause number is the one in the 754 working group's
list of changes from 754-2008
(<https://grouper.ieee.org/groups/msc/ANSI_IEEE-Std-754-2019/background/>), and the operation
names, results and special cases are those of their C binding, ISO/IEC TS 18661-4 (WG14 draft
N1797, 7.12.13a.5 to 7.12.13a.7 and F.10.10a.5 to F.10.10a.7): `scaled_prod`, `scaled_prodsum`
and `scaled_proddiff` compute a scaled product `pr` and a scale factor `sf` with `pr × 2 ^ sf`
the product `∏ pᵢ`, `∏ (pᵢ + qᵢ)` or `∏ (pᵢ - qᵢ)` rounded to the precision of the destination.

The standard leaves the order of association, the width of intermediate results and the choice
of the scale factor to the implementation. Here every finite factor is formed without error (a
sum or a difference of two operands is exact in the dyadic domain, an integer as wide as their
exponent gap), the factors are multiplied without error, and the product is rounded once. So `pr`
is the exact product times `2 ^ -sf` rounded once, and `pr × 2 ^ sf` is the exact product only
when that rounding is exact, which `inexact` reports.

The scale factor is the exponent of the leading bit of the exact product, so the scaled product
lies in `[1, 2)`, the binade of one, which is normal in every format, and the magnitude of `pr`
lies in `[1, 2]`, `2` only through a rounding carry. A destination whose largest finite value is
below two cannot hold every rounding there: a carry to `2` in `FloatFormat.custom 2 2 2 .ieee`,
or the top fraction that `FloatFormat.custom 2 2 3 .finiteMaxNaN` keeps for its NaN. When the
rounding of the scaled product overflows the destination, the scale factor is one more and the
product scaled into `[1/2, 1)` is rounded instead (`Reduction.Internal.productScale`). That binade
lies below the largest finite value, and in such a destination it is normal too, so `pr`, of
magnitude in `[1/2, 1]`, has the same precision.

Special cases (N1797 F.10.10a.5 to F.10.10a.7), with scale factor zero:

* a NaN operand gives a quiet NaN, the first signaling one before the first quiet one, converted
  into the destination by `cast`. A signaling NaN raises `invalid`, and so does a quiet one in a
  destination without NaNs, where `cast` makes it `+0`;
* a sum of two infinities of opposite signs, a difference of two infinities of one sign, and a
  zero factor beside an infinite one raise `invalid` and give a NaN, `+0` in a destination
  without NaNs;
* otherwise an infinite factor gives an infinity and a zero factor a zero, each with the product
  of the signs of all factors. A destination without infinities delivers the infinity as its
  overflow result (`nativeOverflow`: its NaN, or its largest finite value of that sign) and
  raises `overflow` and `inexact`, as `cast` does;
* the empty product is `1` with scale factor zero.

A difference `pᵢ - qᵢ` adds the exact negation of `qᵢ`, so the zero of a format with one zero
counts there as a negative zero.

No operation raises `underflow` or `divideByZero`, and `overflow` only for an infinity that the
destination cannot hold. Otherwise `inexact` reports the one rounding. The scale factor is an
unbounded integer, so it is never out of range.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange

/--
A scaled product `product × β ^ scaleFactor` in the radix `β` of the carrier, with the
exceptions raised in computing it. The carrier `α` is `Model fmt` for the binary descriptor
model, a configured type for stored binary values, and a decimal `Datum`, whose radix is ten.
-/
structure ScaledProduct (α : Type) where
  /-- The scaled product, `pr` in the standard: for a finite nonzero product, of magnitude in
  `[1, β]` when the normal range of the format holds that interval. -/
  product : α
  /-- The scale factor, `sf` in the standard: zero for a zero, an infinity and a NaN. -/
  scaleFactor : Int
  /-- Exceptions raised by the reduction. -/
  status : Numerics.IEEEStatus := {}
  deriving DecidableEq

/-- Carry the product through a conversion of the carrier. Scale factor and flags are kept. -/
def ScaledProduct.map {α β : Type} (convert : α → β) (outcome : ScaledProduct α) :
    ScaledProduct β :=
  { product := convert outcome.product, scaleFactor := outcome.scaleFactor
    status := outcome.status }

namespace Model
namespace Reduction.Internal

/-- One factor of a scaled product, formed without error. -/
inductive Factor (destination : FloatFormat) where
  /-- A finite factor, a zero with its sign included. -/
  | finite (value : Numerics.Dyadic)
  /-- An infinite factor with its sign. -/
  | infinity (negative : Bool)
  /-- A NaN operand, quieted and converted into the destination format. -/
  | nan (value : Model destination) (signaling : Bool)
  /-- A sum of two infinities of opposite signs. -/
  | invalid

/-- The factor that one operand is. -/
def Factor.ofValue {destination source : FloatFormat} (value : Model source) :
    Factor destination :=
  match toDyadic? value with
  | some exact => .finite exact
  | none =>
      if isNaN value then
        .nan (cast source destination (quietNaN value)) (isSignaling value)
      else
        .infinity (signBit value)

/--
The factor that the negation of one operand is: the exact negation of a finite value, so that the
zero of a format with one zero gives a negative zero, and otherwise the factor of `neg value`,
an infinity of the other sign or the NaN of `neg value`.
-/
def Factor.ofNeg {destination source : FloatFormat} (value : Model source) :
    Factor destination :=
  match toDyadic? value with
  | some exact => .finite exact.neg
  | none => Factor.ofValue (neg value)

/--
The exact sum of two factors: a signaling NaN before a quiet one and the left before the right,
infinities of opposite signs invalid, and a zero sum negative only when both terms are.
-/
def Factor.add {destination : FloatFormat} : Factor destination → Factor destination →
    Factor destination
  | .invalid, _ | _, .invalid => .invalid
  | .nan left true, _ => .nan left true
  | .nan left false, .nan right signaling => if signaling then .nan right true else .nan left false
  | .nan left false, _ => .nan left false
  | _, .nan right signaling => .nan right signaling
  | .infinity left, .infinity right => if left == right then .infinity left else .invalid
  | .infinity negative, .finite _ | .finite _, .infinity negative => .infinity negative
  | .finite left, .finite right => .finite (addDyadic left right)

/--
Accumulator of a scaled product: the exact product of the finite factors, and what the
exceptional factors need for the result to be resolved after the traversal.
-/
structure ProductState (destination : FloatFormat) where
  /-- Exact product of the finite factors consumed so far. A zero factor makes it a zero with
  the product of the signs. -/
  exact : Numerics.Dyadic := { negative := false, significand := 1, exponent := 0 }
  /-- Whether an infinite factor has occurred. -/
  sawInfinity : Bool := false
  /-- Product of the signs of the infinite factors. -/
  infinityNegative : Bool := false
  /-- First signaling NaN in traversal order, quieted into the destination format. -/
  signalingNaN : Option (Model destination) := none
  /-- First quiet NaN in traversal order, converted into the destination format. -/
  quietNaN : Option (Model destination) := none
  /-- Whether a factor was a sum of infinities of opposite signs. -/
  generatedInvalid : Bool := false

/-- Consume one factor. -/
def ProductState.push {destination : FloatFormat} (state : ProductState destination) :
    Factor destination → ProductState destination
  | .finite value => { state with exact := Numerics.Dyadic.mul state.exact value }
  | .infinity negative =>
      { state with
        sawInfinity := true
        infinityNegative := Bool.xor state.infinityNegative negative }
  | .nan value true =>
      match state.signalingNaN with
      | some _ => state
      | none => { state with signalingNaN := some value }
  | .nan value false =>
      match state.quietNaN with
      | some _ => state
      | none => { state with quietNaN := some value }
  | .invalid => { state with generatedInvalid := true }

/--
The exponent `s` by which a nonzero exact product is scaled, to `exact × 2 ^ -s`, before its one
rounding into `destination` in `mode`: the exponent of its leading bit, so that the scaled product
lies in `[1, 2)`, or one more when the rounding of that scaled product overflows `destination`,
which happens only in a destination whose largest finite value is below two.
-/
def productScale (destination : FloatFormat) (mode : IEEERoundingMode)
    (exact : Numerics.Dyadic) : Int :=
  let leading : Int := exact.significand.log2
  if dyadicRoundingOverflows destination mode { exact with exponent := -leading } then
    leading + 1
  else
    leading

/--
Resolve the exceptional factors, or scale the exact product by `productScale` and round it once
in `mode`.
-/
def ProductState.finish {destination : FloatFormat} (state : ProductState destination)
    (mode : IEEERoundingMode) : ScaledProduct (Model destination) :=
  let invalid := state.generatedInvalid ||
    (state.sawInfinity && state.exact.significand == 0)
  match state.signalingNaN with
  | some value => { product := value, scaleFactor := 0, status := { invalid := true } }
  | none =>
      match state.quietNaN with
      | some value =>
          { product := value, scaleFactor := 0, status := { invalid := invalid || !isNaN value } }
      | none =>
          if invalid then
            { product := invalidResult destination, scaleFactor := 0
              status := { invalid := true } }
          else if state.sawInfinity then
            let value :=
              nativeOverflow destination (Bool.xor state.infinityNegative state.exact.negative)
            { product := value, scaleFactor := 0
              status := if isInfinite value then .clear else { overflow := true, inexact := true } }
          else if state.exact.significand == 0 then
            { product := zero destination state.exact.negative, scaleFactor := 0 }
          else
            let scale := productScale destination mode state.exact
            let scaled : Numerics.Dyadic := { state.exact with exponent := -scale }
            let product := Internal.Directed.roundDyadic destination mode scaled
            { product
              scaleFactor := scale + state.exact.exponent
              status :=
                { inexact := (dyadicRoundingStatus destination mode scaled product).inexact } }

end Reduction.Internal

/--
IEEE 754-2019 §9.4 `scaledProd` (C `scaled_prod`, N1797 7.12.13a.5 and F.10.10a.5): a scaled
product `pr` and a scale factor `sf`, with `pr` the product `∏ values` times `2 ^ -sf`, formed
without error and rounded once into `destination` in `mode` (nearest-even by default). So
`pr × 2 ^ sf` is the product rounded to the precision of `destination`, and the product itself
when `inexact` is clear. See the module documentation for the scale factor and the special cases.
-/
def scaledProd (destination : FloatFormat) {source : FloatFormat}
    (values : Array (Model source)) (mode : IEEERoundingMode := .nearest) :
    ScaledProduct (Model destination) :=
  (values.foldl (fun state value => state.push (Reduction.Internal.Factor.ofValue value))
    ({} : Reduction.Internal.ProductState destination)).finish mode

/--
The scaled product of the sums (`subtract := false`) or differences (`subtract := true`) of the
corresponding members of two arrays, the kernel of `scaledProdSum` and `scaledProdDiff`. Unequal
lengths are rejected before any arithmetic occurs.
-/
def Reduction.Internal.scaledProdOfSums (destination : FloatFormat)
    {leftFormat rightFormat : FloatFormat}
    (left : Array (Model leftFormat)) (right : Array (Model rightFormat)) (subtract : Bool)
    (mode : IEEERoundingMode) :
    Except Numerics.ReductionError (ScaledProduct (Model destination)) :=
  if left.size = right.size then
    .ok <| ((left.zip right).foldl
      (fun state pair =>
        state.push
          (Factor.add (Factor.ofValue pair.1)
            (if subtract then Factor.ofNeg pair.2 else Factor.ofValue pair.2)))
      ({} : ProductState destination)).finish mode
  else
    .error (.lengthMismatch left.size right.size)

/--
IEEE 754-2019 §9.4 `scaledProdSum` (C `scaled_prodsum`, N1797 7.12.13a.6 and F.10.10a.6): a
scaled product `pr` and a scale factor `sf`, with `pr` the product `∏ (leftᵢ + rightᵢ)` times
`2 ^ -sf`, each sum and the product formed without error and the product rounded once into
`destination` in `mode` (nearest-even by default). So `pr × 2 ^ sf` is the product rounded to the
precision of `destination`, and the product itself when `inexact` is clear. Unequal lengths are an
error.
-/
def scaledProdSum (destination : FloatFormat) {leftFormat rightFormat : FloatFormat}
    (left : Array (Model leftFormat)) (right : Array (Model rightFormat))
    (mode : IEEERoundingMode := .nearest) :
    Except Numerics.ReductionError (ScaledProduct (Model destination)) :=
  Reduction.Internal.scaledProdOfSums destination left right false mode

/--
IEEE 754-2019 §9.4 `scaledProdDiff` (C `scaled_proddiff`, N1797 7.12.13a.7 and F.10.10a.7): a
scaled product `pr` and a scale factor `sf`, with `pr` the product `∏ (leftᵢ - rightᵢ)` times
`2 ^ -sf`, each difference and the product formed without error and the product rounded once into
`destination` in `mode` (nearest-even by default). So `pr × 2 ^ sf` is the product rounded to the
precision of `destination`, and the product itself when `inexact` is clear. Unequal lengths are an
error.
-/
def scaledProdDiff (destination : FloatFormat) {leftFormat rightFormat : FloatFormat}
    (left : Array (Model leftFormat)) (right : Array (Model rightFormat))
    (mode : IEEERoundingMode := .nearest) :
    Except Numerics.ReductionError (ScaledProduct (Model destination)) :=
  Reduction.Internal.scaledProdOfSums destination left right true mode

end Model
end FloatLib.Floats.Formats.BinaryInterchange
