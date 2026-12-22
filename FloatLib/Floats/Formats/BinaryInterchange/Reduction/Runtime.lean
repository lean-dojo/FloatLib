/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Runtime
public import FloatLib.Numerics.Reduction
public import Aesop

/-!
# Correctly rounded binary reductions

`sum` decodes every operand without error, adds in the shared dyadic domain, and rounds once into
the requested destination format. `dot` does the same with exact products. Source and
destination formats may differ, so one API covers ordinary uniform reductions and
mixed-precision accumulation.

Exceptional inputs follow fixed, deterministic rules:

* The first signaling NaN in traversal order is selected and quieted, ahead of every quiet NaN.
* Otherwise the first quiet NaN is selected.
* Opposite-signed infinities and `0 * ∞` raise invalid, even when a quiet NaN supplies the result.
* Infinities of one sign keep that sign.
* Finite inputs accumulate without error and are rounded once.

When source and destination formats agree, NaN payloads are preserved, and cross-format NaNs
follow the ordinary `Model.cast` policy. An infinite result follows the destination's native
overflow rule for its sign, as a cast does. IEEE encodings keep the infinity, a maximum-NaN
encoding returns the NaN of that sign and an FNUZ encoding its one NaN, and fully finite encodings
return the maximum of the same sign. A destination without infinity also raises overflow and
inexact, with ternary value `.lt` for `+∞` and `.gt` for `-∞`.

Empty reductions return positive zero. A sum of zeros with the same sign keeps that sign, while
cancellation and mixed-sign zeros are negative only under rounding toward negative infinity.
FNUZ destinations use positive zero.

One product plus an addend is already IEEE FMA, and larger finite algebraic expressions can use
`ExecFloat.roundOnce`, so there is no initial-addend argument. A repeated FMA chain is a
different operation because it rounds every prefix. It agrees with `dot` only when those
intermediate roundings are exact and the exceptional and signed-zero rules also agree.

The binary reducer and a posit quire share a useful idea, “exact products, then one final
round,” but their machine models differ. This reducer uses an unbounded software dyadic
accumulator with IEEE NaN, infinity, signed-zero, and status semantics. A posit quire is a fixed
`16n`-bit accumulator with NaR and a coefficient-range condition.

The accumulator is one integer, about as wide as the exponent gap of the finite terms plus the
width of their significands (of the exact products in a dot product) plus the carries, which
grow with the logarithm of the number of terms. So in a format with a wide exponent field the cost
grows with that gap. With a 10-bit fraction a sum or a dot product of two arrays whose terms span
the format takes about a second at 30 exponent bits, and from 34 bits the shift is more than
Lean's runtime supports and stops the process.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

namespace Reduction.Internal

/--
Accumulator state used by the transparent reduction kernels.

The state keeps exact finite contributions apart from exceptional inputs, so NaN priority
and infinity cancellation can be resolved after traversal.
-/
structure State (destination : FloatFormat) where
  /-- Exact finite contribution accumulated so far. -/
  exact : Numerics.Dyadic := .zero
  /-- Whether the reduction has consumed at least one finite term. -/
  sawFiniteTerm : Bool := false
  /-- Whether every consumed finite term was a negative zero. -/
  allTermsNegativeZero : Bool := true
  /-- Whether every consumed finite term was a positive zero. -/
  allTermsPositiveZero : Bool := true
  /-- Whether a positive infinity has occurred. -/
  positiveInfinity : Bool := false
  /-- Whether a negative infinity has occurred. -/
  negativeInfinity : Bool := false
  /-- First signaling NaN in traversal order, quieted into the destination format. -/
  signalingNaN : Option (Model destination) := none
  /-- First quiet NaN in traversal order, converted into the destination format. -/
  quietNaN : Option (Model destination) := none
  /-- Whether a product generated an invalid operation such as `0 * ∞`. -/
  generatedInvalid : Bool := false

/-- Record the first NaN of each class while preserving signaling-NaN priority. -/
def State.captureNaN {destination source : FloatFormat}
    (state : State destination) (value : Model source) :
    State destination :=
  if isSignaling value then
    match state.signalingNaN with
    | some _ => state
    | none =>
        { state with
          signalingNaN := some (cast source destination (Model.quietNaN value)) }
  else if isNaN value then
    match state.quietNaN with
    | some _ => state
    | none =>
        { state with
          quietNaN := some (cast source destination (Model.quietNaN value)) }
  else
    state

/-- Add one exact finite term to the shared dyadic accumulator. -/
@[inline] def State.pushExact {destination : FloatFormat}
    (state : State destination) (value : Numerics.Dyadic) :
    State destination :=
  { state with
    exact := Numerics.Dyadic.add state.exact value
    sawFiniteTerm := true
    allTermsNegativeZero :=
      state.allTermsNegativeZero &&
        value.significand == 0 && value.negative
    allTermsPositiveZero :=
      state.allTermsPositiveZero &&
        value.significand == 0 && !value.negative }

/-- Record an infinity sign without discarding a possible opposing infinity. -/
@[inline] def State.pushInfinity {destination : FloatFormat}
    (state : State destination) (negative : Bool) :
    State destination :=
  if negative then
    { state with negativeInfinity := true }
  else
    { state with positiveInfinity := true }

/-- Consume one summand according to the reduction's exceptional-value policy. -/
def State.pushValue {destination source : FloatFormat}
    (state : State destination) (value : Model source) :
    State destination :=
  if hnan : isNaN value = true then
    state.captureNaN value
  else if hinf : isInfinite value = true then
    state.pushInfinity (signBit value)
  else
    let hfinite :=
      isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false value
        (Bool.eq_false_of_not_eq_true hnan)
        (Bool.eq_false_of_not_eq_true hinf)
    state.pushExact (finiteDyadic value hfinite)

/-- Consume one exact product while detecting NaNs, infinities, and `0 * ∞`. -/
def State.pushProduct
    {destination leftFormat rightFormat : FloatFormat}
    (state : State destination)
    (left : Model leftFormat) (right : Model rightFormat) :
    State destination :=
  let state := state.captureNaN left
  let state := state.captureNaN right
  if hnan : (isNaN left || isNaN right) = true then
    state
  else if ((isInfinite left && isZero right) || (isInfinite right && isZero left)) = true then
    { state with generatedInvalid := true }
  else if hinf : (isInfinite left || isInfinite right) = true then
    state.pushInfinity (Bool.xor (signBit left) (signBit right))
  else
    have hnanFields := Bool.or_eq_false_iff.mp (Bool.eq_false_of_not_eq_true hnan)
    have hinfFields := Bool.or_eq_false_iff.mp (Bool.eq_false_of_not_eq_true hinf)
    let hleftFinite :=
      isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false left
        hnanFields.1 hinfFields.1
    let hrightFinite :=
      isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false right
        hnanFields.2 hinfFields.2
    state.pushExact <|
      Numerics.Dyadic.mul
        (finiteDyadic left hleftFinite)
        (finiteDyadic right hrightFinite)

/--
Accumulate a contiguous dot-product slice without allocating a zipped collection.

`index` is the first pair to consume and `remaining` is the number of pairs. The size proofs are
erased after compilation, and they make every array access bounds-safe without a default value.
-/
def dotStateLoop
    {destination leftFormat rightFormat : FloatFormat}
    (left : Array (Model leftFormat)) (right : Array (Model rightFormat))
    (state : State destination) (index remaining : Nat)
    (hleft : index + remaining ≤ left.size)
    (hright : index + remaining ≤ right.size) :
    State destination :=
  match remaining with
  | 0 => state
  | count + 1 =>
      have hleftIndex : index < left.size := by omega
      have hrightIndex : index < right.size := by omega
      dotStateLoop left right
        (state.pushProduct left[index] right[index])
        (index + 1) count (by omega) (by omega)
termination_by remaining

/-- Accumulate every pair in two equal-sized arrays in left-to-right traversal order. -/
@[inline] def dotState
    {destination leftFormat rightFormat : FloatFormat}
    (left : Array (Model leftFormat)) (right : Array (Model rightFormat))
    (hsize : left.size = right.size) :
    State destination :=
  dotStateLoop left right {} 0 left.size (by simp) (by simp [hsize])

/--
Resolve exceptional values or round the exact finite result once.

The ternary value compares a rounded finite result with the exact sum. An exact zero sum, a NaN,
and an invalid result have `.eq`. An infinite result uses `exactInfinityTernary`, which is `.eq`
when the destination keeps the infinity.
-/
def State.finish {destination : FloatFormat}
    (state : State destination) (mode : IEEERoundingMode) :
    IEEEOutcome destination :=
  let invalid := state.generatedInvalid ||
    (state.positiveInfinity && state.negativeInfinity)
  match state.signalingNaN with
  | some value =>
      outcomeWithInvalid value true
  | none =>
      match state.quietNaN with
      | some value =>
          outcomeWithInvalid value (invalid || !isNaN value)
      | none =>
          if invalid then
            outcomeWithInvalid (invalidResult destination) true
          else if state.negativeInfinity || state.positiveInfinity then
            let value := nativeOverflow destination state.negativeInfinity
            { value
              status := if isInfinite value then .clear
                else { overflow := true, inexact := true }
              ternary := exactInfinityTernary state.negativeInfinity value }
          else if state.exact.significand == 0 then
            let negative :=
              state.sawFiniteTerm &&
                (state.allTermsNegativeZero ||
                  (!state.allTermsPositiveZero &&
                    mode == .down))
            outcomeWithInvalid (zero destination negative) false
          else
            let value := Internal.Directed.roundDyadic destination mode state.exact
            dyadicRoundingOutcome destination mode state.exact value

/--
The value of `State.finish`.

The finisher is inlined here, so the compiled value-only reductions compute neither flags nor the
ternary value of the final rounding.
-/
def State.finishValue {destination : FloatFormat}
    (state : State destination) (mode : IEEERoundingMode) : Model destination :=
  (inline (state.finish mode)).value

end Reduction.Internal

namespace Internal

/--
Correctly rounded sum of an array with its IEEE status, the kernel of
`Model.sum destination values (mode := mode) (status := true)`.

Every finite source value is decoded without error, the exact dyadic sum is formed with no
intermediate rounding, and the result is rounded once into `destination`.
-/
def Status.sum (destination : FloatFormat) {source : FloatFormat}
    (values : Array (Model source)) (mode : IEEERoundingMode) :
    IEEEOutcome destination :=
  let state := values.foldl Reduction.Internal.State.pushValue
    ({} : Reduction.Internal.State destination)
  state.finish mode

/--
Correctly rounded sum of an array, the kernel of `Model.sum destination values (mode := mode)`.

The accumulation is that of `Status.sum`, and the final rounding goes through `State.finishValue`,
so no flags or ternary value are computed.
-/
def Value.sum (destination : FloatFormat) {source : FloatFormat}
    (values : Array (Model source)) (mode : IEEERoundingMode) :
    Model destination :=
  let state := values.foldl Reduction.Internal.State.pushValue
    ({} : Reduction.Internal.State destination)
  state.finishValue mode

/--
Correctly rounded dot product of two arrays with its IEEE status, the kernel of
`Model.dot destination left right (mode := mode) (status := true)`.

Each finite pair is multiplied in the exact dyadic domain, all products are added without
rounding, and the result is rounded once into `destination`. Unequal lengths are rejected before
any arithmetic occurs.
-/
def Status.dot (destination : FloatFormat)
    {leftFormat rightFormat : FloatFormat}
    (left : Array (Model leftFormat)) (right : Array (Model rightFormat))
    (mode : IEEERoundingMode) :
    Except Numerics.ReductionError (IEEEOutcome destination) :=
  if hsize : left.size = right.size then
    let state : Reduction.Internal.State destination :=
      Reduction.Internal.dotState left right hsize
    .ok (state.finish mode)
  else
    .error (.lengthMismatch left.size right.size)

/--
Correctly rounded dot product of two arrays, the kernel of
`Model.dot destination left right (mode := mode)`.

The length check and the accumulation are those of `Status.dot`, and the final rounding goes
through `State.finishValue`, so no flags or ternary value are computed.
-/
def Value.dot (destination : FloatFormat)
    {leftFormat rightFormat : FloatFormat}
    (left : Array (Model leftFormat)) (right : Array (Model rightFormat))
    (mode : IEEERoundingMode) :
    Except Numerics.ReductionError (Model destination) :=
  if hsize : left.size = right.size then
    let state : Reduction.Internal.State destination :=
      Reduction.Internal.dotState left right hsize
    .ok (state.finishValue mode)
  else
    .error (.lengthMismatch left.size right.size)

end Internal

/--
Correctly rounded sum of an array in `mode` (nearest-even by default).

Every finite source value is decoded without error, the exact dyadic sum is formed with no
intermediate rounding, and the result is rounded once into `destination`. With `status := true`
the result is the `IEEEOutcome` carrying the exception flags and the ternary value of that one
rounding. `Reduction.value_sum` states that its value is the sum, so every theorem about the
status form describes the value.
-/
@[macro_inline] def sum (destination : FloatFormat) {source : FloatFormat}
    (values : Array (Model source)) (mode : IEEERoundingMode := .nearest)
    (status : Bool := false) :
    match status with
    | true => IEEEOutcome destination
    | false => Model destination :=
  match status with
  | true => Internal.Status.sum destination values mode
  | false => Internal.Value.sum destination values mode

/-- List entry point for correctly rounded summation, with the options of `sum`. -/
@[macro_inline] def sumList (destination : FloatFormat) {source : FloatFormat}
    (values : List (Model source)) (mode : IEEERoundingMode := .nearest)
    (status : Bool := false) :
    match status with
    | true => IEEEOutcome destination
    | false => Model destination :=
  sum destination values.toArray mode status

/--
Correctly rounded dot product of two arrays in `mode` (nearest-even by default).

Each finite pair is multiplied in the exact dyadic domain, all products are added without
rounding, and the result is rounded once into `destination`. Unequal lengths are rejected before
any arithmetic occurs. With `status := true` the successful result is the `IEEEOutcome` carrying
the exception flags and the ternary value. `Reduction.map_value_dot` states that its value and
its errors are those of the value form.
-/
@[macro_inline] def dot (destination : FloatFormat)
    {leftFormat rightFormat : FloatFormat}
    (left : Array (Model leftFormat)) (right : Array (Model rightFormat))
    (mode : IEEERoundingMode := .nearest) (status : Bool := false) :
    Except Numerics.ReductionError (match status with
      | true => IEEEOutcome destination
      | false => Model destination) :=
  match status with
  | true => Internal.Status.dot destination left right mode
  | false => Internal.Value.dot destination left right mode

/-- List entry point for a correctly rounded dot product, with the options of `dot`. -/
@[macro_inline] def dotList (destination : FloatFormat)
    {leftFormat rightFormat : FloatFormat}
    (left : List (Model leftFormat)) (right : List (Model rightFormat))
    (mode : IEEERoundingMode := .nearest) (status : Bool := false) :
    Except Numerics.ReductionError (match status with
      | true => IEEEOutcome destination
      | false => Model destination) :=
  dot destination left.toArray right.toArray mode status

end Model
end FloatLib.Floats.Formats.BinaryInterchange
