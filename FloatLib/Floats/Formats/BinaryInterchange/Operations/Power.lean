/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.Runtime
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Runtime
public import FloatLib.Floats.Formats.BinaryInterchange.Operations.Compare.Runtime
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Certified.Runtime
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Recommended.Runtime

/-!
# Executable floating-point powers

`Model.pow` gives every `FloatFormat` one deterministic power policy. For an IEEE descriptor, a
finite nonzero base and a finite integral exponent give a correctly rounded result whenever that
result is finite: its decoded value is the nearest-even rounding of the exact power, as for
`Model.pown`. Small exact powers go to `pown` itself. Larger ones use directed enclosures of
`|x|^n`, built by binary exponentiation at a working precision derived from the format. Repeated
squaring stops as soon as the enclosure lies beyond the overflow threshold or below half the least
subnormal, so an exponent is never expanded into an integer when the answer is already an overflow
or a zero. If the endpoints of an enclosure round to different values, it is refined at a higher
precision, and exact evaluation is the last resort.

Integer exponents are classified from their dyadic representation. The classifier records sign,
parity and an optional bounded magnitude, and it never builds an integer whose bit length the
floating-point exponent field controls. Formats with wide exponent fields need that.

A finite positive base with any other finite exponent goes to `Transcendentals.Certified.pow`. It
refines proved enclosures of `exp (y * log x)` until both endpoints round to the same finite
value, so an accepted result is the nearest-even rounding of the real power. A certified range
failure, from a power at or above the overflow threshold, delivers positive overflow right away.
On a descriptor other than IEEE the search does not run, and
`Transcendentals.CorrectlyRounded.pow`, the `pow` of IEEE 754-2019 §9.2, decides the result: it
orders the real power against rationals by exact comparisons and rounds it once, on every
descriptor. On an IEEE descriptor an inconclusive search (an exact result on a rounding boundary,
or an exhausted budget) goes to `Power.scaledPow`, which decides the rounding by the same kind of
exact comparisons with the powers of two kept apart: the base is `scaled * 2 ^ logB`, the power is
rounded divided by a power of two `2 ^ scale` near it in the format whose bias is moved by `scale`,
and `RationalPower.compareScaled` compares `scaled ^ y * 2 ^ (y * logB - scale)` with each
candidate. So in a format with a wide exponent field neither the base nor the result is built as
a rational. `Operations.PowerProof` proves that for an IEEE descriptor every finite result at a
finite positive base and a finite exponent is the nearest-even rounding of the real power, and that
on every other descriptor a non-integral exponent gives the nearest rounding of the real power.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

namespace Power

/-- Largest magnitude recorded in `smallMagnitude?`: 256, a direct-evaluation threshold,
not a restriction on the storage width of the exponent. -/
def smallPowLimit : Nat :=
  UInt8.size

/--
Information needed to evaluate a finite integral floating-point exponent.

`smallMagnitude?` is populated if and only if the magnitude is at most `smallPowLimit`.
-/
structure IntegerExponent where
  /-- Whether the nonzero integer is negative. -/
  negative : Bool
  /-- Whether its magnitude is odd. -/
  odd : Bool
  /-- Its magnitude when small enough for direct evaluation. -/
  smallMagnitude? : Option Nat
  deriving Repr, DecidableEq

/-- Return a magnitude when it is within the direct evaluation limit. -/
@[inline] def smallMagnitude (magnitude : Nat) : Option Nat :=
  if magnitude ≤ smallPowLimit then some magnitude else none

/--
Classify a finite dyadic as an integer.

For a nonnegative dyadic exponent, the left shift is bounded by `log₂ smallPowLimit`, and the
shifted magnitude is then checked against the limit. For a negative exponent, divisibility is
checked only when the right shift is no greater than the significand's leading bit index.
-/
def classifyIntegerDyadic? (value : Numerics.Dyadic) : Option IntegerExponent :=
  if value.significand == 0 then
    some { negative := false, odd := false, smallMagnitude? := some 0 }
  else
    match value.exponent with
    | .ofNat shift =>
        let odd := shift == 0 && value.significand % 2 == 1
        let small? :=
          if shift ≤ Nat.log2 smallPowLimit then
            smallMagnitude (Nat.shiftLeft value.significand shift)
          else
            none
        some { negative := value.negative, odd, smallMagnitude? := small? }
    | .negSucc shift =>
        let denominatorShift := shift + 1
        if Nat.log2 value.significand < denominatorShift then
          none
        else
          let magnitude := Nat.shiftRight value.significand denominatorShift
          if Nat.shiftLeft magnitude denominatorShift == value.significand then
            some
              { negative := value.negative
                odd := magnitude % 2 == 1
                smallMagnitude? := smallMagnitude magnitude }
          else
            none

/-- Classify an executable finite value as an integer exponent. -/
@[inline] def classifyInteger? {fmt : FloatFormat}
    (value : Model fmt) : Option IntegerExponent :=
  (toDyadic? value).bind classifyIntegerDyadic?

/--
Repeated rounded multiplication with recurrence `p₀ = 1`, `pₙ₊₁ = base * pₙ`.

Each step rounds, so this is not the correctly rounded power. `pow` uses `integerPower?`.
-/
def powNatLinear {fmt : FloatFormat} (base : Model fmt) : Nat → Model fmt
  | 0 => posOne fmt
  | exponent + 1 => mul base (powNatLinear base exponent)

/-! ## Correctly rounded integral exponents -/

/--
A nonnegative dyadic `mantissa * 2^exponent`, used as one endpoint of a power enclosure.

Only the mantissa and the exponent are stored, so the value is never materialized as a rational
while its exponent may be far outside the destination range.
-/
structure Endpoint where
  /-- Natural significand. -/
  mantissa : Nat
  /-- Power-of-two scale. -/
  exponent : Int
  deriving Repr, DecidableEq

namespace Endpoint

/-- Exact rational value of an endpoint. -/
@[inline] def toRat (x : Endpoint) : Rat := (x.mantissa : Rat) * 2 ^ x.exponent

/-- The endpoint with value one. -/
@[inline] def one : Endpoint := ⟨1, 0⟩

/-- Exact product of two endpoints. -/
@[inline] def mul (x y : Endpoint) : Endpoint :=
  ⟨x.mantissa * y.mantissa, x.exponent + y.exponent⟩

/-- Number of low mantissa bits above a budget of `precision` significant bits. -/
@[inline] def excess (precision : Nat) (x : Endpoint) : Nat :=
  (Nat.log2 x.mantissa + 1) - precision

/-- Truncate toward zero to at most `precision` significant bits. -/
@[inline] def truncDown (precision : Nat) (x : Endpoint) : Endpoint :=
  let shift := excess precision x
  ⟨x.mantissa >>> shift, x.exponent + shift⟩

/-- Truncate away from zero to at most `precision` significant bits, plus a possible carry. -/
@[inline] def truncUp (precision : Nat) (x : Endpoint) : Endpoint :=
  let shift := excess precision x
  let kept := x.mantissa >>> shift
  ⟨if kept <<< shift == x.mantissa then kept else kept + 1, x.exponent + shift⟩

/-- A sufficient test for `2^bound ≤ x`, read from the leading bit. -/
@[inline] def geTwoPow (x : Endpoint) (bound : Int) : Bool :=
  x.mantissa != 0 && decide (bound ≤ (Nat.log2 x.mantissa : Int) + x.exponent)

/-- A sufficient test for `x ≤ 2^bound`, read from the leading bit. -/
@[inline] def leTwoPow (x : Endpoint) (bound : Int) : Bool :=
  decide ((Nat.log2 x.mantissa : Int) + 1 + x.exponent ≤ bound)

end Endpoint

/--
Directed enclosure of `base ^ exponent` by binary exponentiation.

The first component is rounded down and the second up at every product, each to at most
`precision` significant bits.
-/
def powBounds (precision : Nat) (base : Endpoint) (exponent : Nat) : Endpoint × Endpoint :=
  if exponent = 0 then (Endpoint.one, Endpoint.one)
  else
    let half := powBounds precision base (exponent / 2)
    let lower := Endpoint.truncDown precision (half.1.mul half.1)
    let upper := Endpoint.truncUp precision (half.2.mul half.2)
    if exponent % 2 = 1 then
      (Endpoint.truncDown precision (lower.mul base), Endpoint.truncUp precision (upper.mul base))
    else (lower, upper)
termination_by exponent
decreasing_by omega

/-- Result of repeated squaring of an enclosure against the destination range. -/
inductive Screen where
  /-- The exact power is at least `2 ^ above`. -/
  | above
  /-- The exact power is at most `2 ^ below`. -/
  | below
  /-- The exact power lies between the two endpoints. -/
  | bounds (lower upper : Endpoint)
  deriving Repr, DecidableEq

/--
Square an enclosure `remaining` times, stopping early once it lies beyond `2 ^ above` (with
`above ≥ 0`) or below `2 ^ below` (with `below ≤ 0`). Both regions are closed under squaring,
so an early stop also decides every further squaring.
-/
def squareScreen (precision : Nat) (above below : Int) :
    Nat → Endpoint → Endpoint → Screen
  | remaining, lower, upper =>
    if lower.geTwoPow (max above 0) then .above
    else if upper.leTwoPow (min below 0) then .below
    else
      match remaining with
      | 0 => .bounds lower upper
      | remaining + 1 =>
          squareScreen precision above below remaining
            (Endpoint.truncDown precision (lower.mul lower))
            (Endpoint.truncUp precision (upper.mul upper))

/--
Accept a signed rational enclosure `[lower, upper]` when both endpoints round to the same
finite value.
-/
@[inline] def roundEnclosure? (fmt : FloatFormat) (lower upper : Rat) : Option (Model fmt) :=
  let low := roundAlgebraicRat fmt lower
  if isFinite low = true ∧ low = roundAlgebraicRat fmt upper then some low else none

/-- Working precisions tried in turn: a first guess from the format, then three doublings. -/
@[inline] def workingPrecisions (fmt : FloatFormat) : List Nat :=
  let first := 2 * (fmt.fracWidth + 1) + 2 * (Nat.log2 (AlgebraicRounding.exponentSpan fmt) + 1)
    + 64
  [first, 2 * first, 4 * first, 8 * first]

/--
One enclosure attempt for `(base ^ (magnitude * 2^shift)) ^ (±1)` at a fixed precision.

`reciprocal` selects the negative exponent and `negative` the sign of the result. Screening
returns an overflow or a signed zero. Otherwise both enclosure endpoints must round to the same
finite value. For an IEEE descriptor, every finite result is nearest-even rounding of the exact
target. Every other outcome is `none`.
-/
def attempt (fmt : FloatFormat) (precision : Nat) (negative reciprocal : Bool)
    (base : Endpoint) (magnitude shift : Nat) : Option (Model fmt) :=
  let upperBound := AlgebraicRounding.upperExponent fmt
  let lowerBound := AlgebraicRounding.lowerExponent fmt
  let above := if reciprocal then -lowerBound else upperBound
  let below := if reciprocal then -upperBound else lowerBound
  let cap := precision + 2 * (Nat.log2 (AlgebraicRounding.exponentSpan fmt) + 1) + 16
  let start := powBounds precision base magnitude
  match squareScreen precision above below (min shift cap) start.1 start.2 with
  | .above => some (if reciprocal then zero fmt negative else nativeOverflow fmt negative)
  | .below => some (if reciprocal then nativeOverflow fmt negative else zero fmt negative)
  | .bounds lower upper =>
      if cap < shift || lower.mantissa = 0 || !upper.leTwoPow (max above 0 + 1) ||
          !lower.geTwoPow (min below 0 - 1) then none
      else
        let low := if reciprocal then upper.toRat⁻¹ else lower.toRat
        let high := if reciprocal then lower.toRat⁻¹ else upper.toRat
        if negative then roundEnclosure? fmt (-high) (-low) else roundEnclosure? fmt low high

/-- The integer `(-1)^negative * magnitude * 2^shift`, materialized only for `pown`. -/
@[inline] def integralValue (negative : Bool) (magnitude shift : Nat) : Int :=
  if negative then -((magnitude <<< shift : Nat) : Int) else ((magnitude <<< shift : Nat) : Int)

/-- Inclusive bit budget for the initial exact `pown` path: 65536 bits, independent of the
input format. The fallback to `pown` after enclosure refinement has no such budget. -/
def exactBitBudget : Nat :=
  UInt16.size

/--
Decompose an integral dyadic as `±magnitude * 2^shift`, returning `none` for a non-integer.
The sign is the dyadic's sign field.
-/
def integralParts? (value : Numerics.Dyadic) : Option (Nat × Nat) :=
  match value.exponent with
  | .ofNat shift => some (value.significand, shift)
  | .negSucc shift =>
      let magnitude := value.significand >>> (shift + 1)
      if magnitude <<< (shift + 1) == value.significand then some (magnitude, 0) else none

/--
Integer power of a finite nonzero base with dyadic representation `b`, for the integer
`(-1)^negativeExponent * magnitude * 2^shift`. For an IEEE descriptor, a finite result is
correctly rounded.

Small exact results use `pown`. A base of magnitude one gives a signed one. Otherwise
directed enclosures are refined through `workingPrecisions`, and if none decides the result, it
falls back to exact evaluation by `pown`. `exactBudget` bounds the exact work in the first case.
-/
def integerPowerWith {fmt : FloatFormat} (exactBudget : Nat) (base : Model fmt)
    (b : Numerics.Dyadic) (negativeExponent : Bool) (magnitude shift : Nat) : Model fmt :=
  let odd := shift == 0 && magnitude % 2 == 1
  let negative := b.negative && odd
  if shift ≤ 64 &&
      (magnitude <<< shift) * (Nat.log2 b.significand + 1 + b.exponent.natAbs) ≤ exactBudget then
    pown base (integralValue negativeExponent magnitude shift)
  else if b.significand == 1 <<< Nat.log2 b.significand &&
      (Nat.log2 b.significand : Int) + b.exponent == 0 then
    roundAlgebraicRat fmt (if negative then -1 else 1)
  else
    let endpoint : Endpoint := ⟨b.significand, b.exponent⟩
    match (workingPrecisions fmt).findSome? fun precision =>
        attempt fmt precision negative negativeExponent endpoint magnitude shift with
    | some result => result
    | none => pown base (integralValue negativeExponent magnitude shift)

/--
Power of a finite base by a finite integral exponent, or `none` when either input is nonfinite
or the exponent is not an integer. For an IEEE descriptor and a nonzero base, a finite result is
nearest-even rounding of the exact real power.
-/
def integerPower? {fmt : FloatFormat} (base exponent : Model fmt) : Option (Model fmt) :=
  match toDyadic? base, toDyadic? exponent with
  | some b, some y =>
      (integralParts? y).map fun parts =>
        integerPowerWith exactBitBudget base b y.negative parts.1 parts.2
  | _, _ => none

/--
Search budget of the certified search in `pow`: eight enclosure attempts after the overflow and
underflow screens. When the argument grid limits the width, the schedule doubles the working
precision every second attempt and ends near eight times the first precision. An exact result on
a rounding boundary generally does not settle, and the budget bounds the attempts made before the
fallback.
-/
def certifiedBudget : Certified.Budget := { maxAttempts := 8 }

/-! ## Rounding by exact comparisons with the power of two kept apart -/

/--
`fmt` with its exponent bias moved to `bias`, clamped to the biases that its encoding allows (from
one to the largest finite exponent field). The layout and the encoding are those of `fmt`, and the
rounding grid is that of `fmt` divided by `2 ^ rebiasScale fmt bias` (`roundAt_mul_two_zpow_neg`).
-/
def rebias (fmt : FloatFormat) (bias : ℤ) : FloatFormat :=
  FloatFormat.custom fmt.expWidth fmt.fracWidth
    (max 1 (min bias.toNat (fmt.encoding.maxFiniteExponent fmt.expWidth))) fmt.encoding
    fmt.expWidth_ge_two fmt.fracWidth_pos (lt_of_lt_of_le Nat.one_pos (le_max_left _ _))
    (max_le (fmt.exponentBias_pos.trans_le fmt.exponentBias_le_maxFinite) (min_le_right _ _))

/-- The move of the bias in `rebias fmt bias`: its exponent bias minus that of `fmt`. -/
def rebiasScale (fmt : FloatFormat) (bias : ℤ) : ℤ :=
  ((rebias fmt bias).exponentBias : ℤ) - fmt.exponentBias

/--
Round into `fmt` the real number `r` whose quotient by `2 ^ rebiasScale fmt bias` the comparator
`compare` locates: `ComparisonRounding.round` rounds that quotient to nearest even in
`rebias fmt bias`, and the value it delivers times `2 ^ rebiasScale fmt bias` is rounded in `fmt`
(`Enclosure.roundEndpoint`), which is exact or the overflow. The rationals that the comparisons and
the two roundings form are those of the quotient, so a result near the ends of a wide exponent range
costs no more than one near one when `bias` puts the quotient near one. For an IEEE descriptor and a
positive `r`, a finite result is the nearest-even rounding of `r` (`toReal_roundRebiased`).
-/
def roundRebiased (fmt : FloatFormat) (bias : ℤ) (compare : ℚ → Ordering) : Model fmt :=
  match toRat? (ComparisonRounding.round (rebias fmt bias) compare .nearest) with
  | some value => Transcendentals.Enclosure.roundEndpoint fmt value (rebiasScale fmt bias)
  | none => nativeOverflow fmt false

/--
An integer near the binary logarithm of `(scaled * 2 ^ logB) ^ exponent` for a positive `scaled`:
`exponent * logB` plus `exponent` times the quotient of the lower ends of the enclosures of
`log scaled` and of `log 2` on a grid of eight bits beyond the bit length of `exponent`. With every
integer `scaledPow` is correctly rounded (`toReal_roundRebiased` holds for every bias); this one
keeps the rounded quotient near one, so that the rationals of the comparisons stay short.
-/
def powerScale (scaled : ℚ) (logB : ℤ) (exponent : ℚ) : ℤ :=
  let grid := Transcendentals.Certified.magnitudeBits exponent + 8
  ⌊exponent * logB + exponent * ((Transcendentals.Certified.logReduced scaled grid).lo : ℚ) /
    ((Numerics.Enclosure.Constants.ln2Grid grid).lo : ℚ)⌋

/--
The nearest-even rounding of `base ^ exponent` for an IEEE descriptor, a finite positive base and a
finite exponent, by exact comparisons that form neither the rational of the base nor that of the
result. With `base = scaled * 2 ^ logB` (`Certified.splitTwoPow`) and the bias moved by about the
binary logarithm of the power (`powerScale`), `roundRebiased` rounds the power, located through its
quotient by `2 ^ scale` with `scale` the move of the bias, by the comparator
`RationalPower.compareScaled` of `scaled ^ exponent * 2 ^ (exponent * logB - scale)`. Its domain
is a finite positive base and a finite exponent, the only operands `pow` passes, and
`toReal_scaledPow` assumes it. Outside it the result is not the power: a finite base is read
without its sign, so `scaledPow (-1) 1` is `+1`, and a NaN or an infinite operand gives positive
overflow.
-/
def scaledPow {fmt : FloatFormat} (base exponent : Model fmt) : Model fmt :=
  match toDyadic? base, toRat? exponent with
  | some a, some y =>
      let split := Transcendentals.Certified.splitTwoPow (a.significand : ℚ)
      let logB := split.2 + a.exponent
      let bias := fmt.exponentBias + powerScale split.1 logB y
      roundRebiased fmt bias
        (Numerics.RationalPower.compareScaled split.1 y (y * logB - rebiasScale fmt bias))
  | _, _ => nativeOverflow fmt false

end Power

/--
Deterministic executable floating-point exponentiation.

The special cases, in branch order:

* `x^(+-0) = 1`, including a quiet-NaN base. A signaling-NaN base is quieted
  (IEEE 754-2019 §9.2.1 and §6.2).
* `1^y = 1` except for a signaling-NaN exponent.
* Infinite exponents are classified by `|x|` relative to one.
* Signed zero and infinite bases give a zero or an overflow, negative if and only if the base is
  negative and the exponent is an odd integer.
* A finite nonzero base with a finite integral exponent uses `Power.integerPower?`. For an IEEE
  descriptor, a finite result is correctly rounded.
* Otherwise a finite negative base is invalid, and a positive one uses the certified enclosure
  search `Transcendentals.Certified.pow`. Its accepted results are correctly rounded and a
  certified range failure gives positive overflow. On a descriptor other than IEEE, where the
  search does not run, the result is the value of `Transcendentals.CorrectlyRounded.pow` to
  nearest even, which is correctly rounded on every descriptor. On an IEEE descriptor an
  inconclusive search takes `Power.scaledPow`, which decides the rounding by exact comparisons
  with the power of two of the base and of the result kept apart.
-/
def pow {fmt : FloatFormat} (base exponent : Model fmt) : Model fmt :=
  if isZero exponent && !isSignaling base then
    posOne fmt
  else if compare base (posOne fmt) = some .eq && !isSignaling exponent then
    posOne fmt
  else
    match chooseNaN2 base exponent with
    | some nan => nan
    | none =>
        if compare exponent (posOne fmt) = some .eq then
          base
        else if isInfinite exponent then
          match compare (abs base) (posOne fmt) with
          | some .lt =>
              if signBit exponent then nativeOverflow fmt false else zero fmt false
          | some .eq => posOne fmt
          | some .gt =>
              if signBit exponent then zero fmt false else nativeOverflow fmt false
          | none => invalidResult fmt
        else
          match compare base (zero fmt false) with
          | some .eq =>
              match Power.classifyInteger? exponent with
              | some metadata =>
                  match compare exponent (zero fmt false) with
                  | some .lt =>
                      nativeOverflow fmt (signBit base && metadata.odd)
                  | some .gt =>
                      zero fmt (signBit base && metadata.odd)
                  | _ => zero fmt false
              | none =>
                  match compare exponent (zero fmt false) with
                  | some .lt => nativeOverflow fmt false
                  | _ => zero fmt false
          | _ =>
              if isInfinite base then
                let negative :=
                  signBit base && (Power.classifyInteger? exponent).any (·.odd)
                match compare exponent (zero fmt false) with
                | some .lt => zero fmt negative
                | _ => nativeOverflow fmt negative
              else
                match Power.integerPower? base exponent with
                | some result => result
                | none =>
                    if signBit base then invalidResult fmt
                    else
                      match Transcendentals.Certified.pow base exponent Power.certifiedBudget with
                      | .ok result => result
                      | .error .range => nativeOverflow fmt false
                      | .error .unsupportedFormat =>
                          (Transcendentals.CorrectlyRounded.pow base exponent).value
                      | .error _ => Power.scaledPow base exponent

end Model
end FloatLib.Floats.Formats.BinaryInterchange
