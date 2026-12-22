/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Model.ExactValue
public import FloatLib.Floats.Formats.BinaryInterchange.Operations.Compare.Runtime
public meta import FloatLib.Tactic.IEEENames -- shake: keep (public reexport)
public import FloatLib.Tactic.IEEENames

import FloatLib.Numerics.Bitwise

/-!
# Standard operations beyond basic arithmetic

Remainder, integral rounding and the exponent operations work on exact dyadics, with the same
rounding modes, format policies and exception status as the arithmetic primitives. Like the
arithmetic operations, each has one name with options: `roundToIntegral x (mode := .up)`,
`scale x n (mode := .down) (status := true)`, `remainder x y (status := true)`. Integral rounding
and scaling take a rounding direction. The rounded binary exponent always rounds to nearest-even,
and remainder, `nextUp`, `nextDown`, `minimumNumber` and `maximumNumber` are exact, so these take
only `status`. With `status := true`, `nextUp` and its three siblings report the `invalid` signal
that a signaling NaN operand owes.

Each public operation is a small `@[macro_inline]` selector that tests `status` before computing
anything, and the kernels it selects live in `Model.Internal.Status` and `Model.Internal.Value`.
Integral rounding, scaling and the rounded binary exponent carry `@[specialize fmt]`. A module that
calls them with a closed format compiles a copy specialized to that descriptor term, and calls
that spell the same descriptor alike share it. Other callers run the compiled generic body. Their
value kernels inline the status body and compute no flags or ternary value.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Numerics

/--
Round an exact dyadic to an integer in the selected direction.

The result is an unbounded `Int`, and converting it back to a floating-point format is a separate
step. Large negative exponents are handled by right shifts, so this operation does
not construct a power of two merely to discard fractional bits. Nearest-away rounding and rounding
away from zero apply `Numerics.roundShiftRight` to the magnitude. They select the integers of IEEE
754-2019 roundToIntegralTiesToAway (C23 draft N3220 Annex F.3, Table F.2) and of MPFR's
`mpfr_rint` under `MPFR_RNDA`.
-/
def roundDyadicToInt (mode : IEEERoundingMode) (value : Numerics.Dyadic) : Int :=
  if value.significand == 0 then
    0
  else
    let magnitude :=
      match value.exponent with
      | .ofNat shift => Nat.shiftLeft value.significand shift
      | .negSucc shift =>
          let discardedBits := shift + 1
          let quotient := Nat.shiftRight value.significand discardedBits
          let remainder := Numerics.shiftRightRemainder value.significand discardedBits
          match mode with
          | .nearest =>
              Numerics.roundShiftRightEven value.significand discardedBits
          | .nearestAway =>
              Numerics.roundShiftRight .nearestAway value.significand discardedBits
          | .towardZero => quotient
          | .up =>
              if value.negative || remainder == 0 then quotient else quotient + 1
          | .down =>
              if !value.negative || remainder == 0 then quotient else quotient + 1
          | .away => Numerics.roundShiftRight .up value.significand discardedBits
    if value.negative then -Int.ofNat magnitude else Int.ofNat magnitude

/-- Whether an exact dyadic already denotes an integer. -/
def dyadicIsIntegral (value : Numerics.Dyadic) : Bool :=
  if value.significand == 0 then
    true
  else
    match value.exponent with
    | .ofNat _ => true
    | .negSucc shift =>
        Numerics.shiftRightRemainder value.significand (shift + 1) == 0

namespace Operations.Internal

/--
Construct an exact dyadic remainder from the division facts needed by nearest-even rounding.

The caller supplies the truncated quotient's parity and the ordinary nonnegative remainder.
Direct division and logarithmic modular reduction both call it, so they share the same sign, tie,
and signed-zero behavior.
-/
@[inline] def remainderFromDivision
    (dividendNegative quotientOdd : Bool)
    (remainder denominator : Nat) (exponent : Int) : Numerics.Dyadic :=
  let roundsUp :=
    Numerics.nearestEvenRoundsUp quotientOdd remainder denominator
  let magnitude :=
    if roundsUp then denominator - remainder else remainder
  { negative :=
      if magnitude == 0 then dividendNegative
      else if roundsUp then !dividendNegative else dividendNegative
    significand := magnitude
    exponent }

end Operations.Internal

/--
Exact IEEE remainder of two finite dyadics with a nonzero divisor.

The selected integer quotient is nearest to `dividend / divisor`, with ties to even. When the
dividend has the larger binary exponent, its shifted significand is reduced modulo twice the
divisor by logarithmic modular exponentiation. This avoids constructing a natural number whose
size is proportional to an arbitrary exponent gap.
-/
def remainderDyadic
    (dividend divisor : Numerics.Dyadic) (_hdivisor : divisor.significand ≠ 0) :
    Numerics.Dyadic :=
  if dividend.significand == 0 then
    dividend
  else
    if divisor.exponent ≤ dividend.exponent then
      let shift := Int.toNat (dividend.exponent - divisor.exponent)
      let modulus := 2 * divisor.significand
      let scaledResidue :=
        (dividend.significand % modulus *
          Numerics.modularPow 2 shift modulus) % modulus
      let remainder := scaledResidue % divisor.significand
      let quotientOdd := divisor.significand ≤ scaledResidue
      Operations.Internal.remainderFromDivision
        dividend.negative quotientOdd remainder divisor.significand divisor.exponent
    else
      let shift := Int.toNat (divisor.exponent - dividend.exponent)
      if (2 * dividend.significand).log2 < shift then
        dividend
      else
        let scaledDivisor := Nat.shiftLeft divisor.significand shift
        let quotient := dividend.significand / scaledDivisor
        let remainder := dividend.significand % scaledDivisor
        Operations.Internal.remainderFromDivision
          dividend.negative (quotient % 2 == 1)
          remainder scaledDivisor dividend.exponent

namespace Internal.Status

/--
IEEE remainder with exception status, the kernel of
`Model.remainder dividend divisor (status := true)`.

For finite IEEE operands with a nonzero divisor, the remainder is representable
(`remainder_exact`), and this branch returns clear status and the ternary value `.eq`.
NaNs propagate with signaling operands first, then the left operand. Otherwise, a zero divisor or
infinite dividend raises `invalid`, while a finite dividend modulo infinity is unchanged. Every
branch has the ternary value `.eq`.
-/
def remainder {fmt : FloatFormat}
    (dividend divisor : Model fmt) : IEEEOutcome fmt :=
  match exactValue dividend, exactValue divisor with
  | .nan _ true _, _ =>
      outcomeWithInvalid (quietNaN dividend) true
  | _, .nan _ true _ =>
      outcomeWithInvalid (quietNaN divisor) true
  | .nan _ false _, _ =>
      outcomeWithInvalid (quietNaN dividend) false
  | _, .nan _ false _ =>
      outcomeWithInvalid (quietNaN divisor) false
  | .infinity _, _ =>
      outcomeWithInvalid (invalidResult fmt) true
  | .finite _, .infinity _ =>
      outcomeWithInvalid dividend false
  | .finite exactDividend, .finite exactDivisor =>
      if hdivisor : exactDivisor.significand = 0 then
        outcomeWithInvalid (invalidResult fmt) true
      else
        let exact := remainderDyadic exactDividend exactDivisor hdivisor
        let value :=
          if exact.significand == 0 then
            zero fmt exactDividend.negative
          else
            Model.roundDyadic fmt exact
        outcomeWithInvalid value false

end Internal.Status

/--
IEEE 754-2019 §5.3.1 `remainder`: `dividend - n * divisor` for the integer `n` nearest to the
exact quotient, ties to even. The result is exact, so there is no rounding option. With
`status := true` the result is the `IEEEOutcome` carrying the `invalid` flag of a signaling NaN
operand, and of a zero divisor or an infinite dividend when neither operand is a NaN.
-/
@[macro_inline] def remainder {fmt : FloatFormat} (dividend divisor : Model fmt)
    (status : Bool := false) :
    match status with
    | true => IEEEOutcome fmt
    | false => Model fmt :=
  match status with
  | true => Internal.Status.remainder dividend divisor
  | false => (Internal.Status.remainder dividend divisor).value

namespace Internal.Status

/--
IEEE 754-2019 §5.9 `roundToIntegralExact` in rounding direction `mode`, the kernel of
`Model.roundToIntegral value (mode := mode) (status := true)`.

The exact dyadic is rounded to an integer, then encoded in the same direction. Zero preserves the
input sign when the format supports signed zero. A signaling NaN raises `invalid`, and a
fractional finite input raises `inexact`.

`overflow` is raised only for descriptors whose finite range ends below the rounded integer. Every
IEEE interchange format satisfies `fmt.fracWidth ≤ fmt.maxNormalExponent`, and
`roundToIntegral_overflow_eq_false` shows that no overflow is possible there, so on an IEEE
descriptor with that range the overflow test is skipped. The range test is stated over natural
numbers, `fmt.fracWidth + fmt.exponentBias ≤ fmt.maxFiniteExpField`, so a closed format folds it
at compile time. `roundToIntegral_status_of_finite` states the finite outcome with the encoder's
overflow classification. A custom descriptor uses its declared overflow behavior, so an overflow
result need not be integral.

The ternary value compares the delivered value with the input, as MPFR's `mpfr_rint` does, so
`inexact` does not determine it. A saturating descriptor can deliver its own fractional input,
with `inexact` raised and the ternary value `.eq`.
-/
@[specialize fmt] def roundToIntegral {fmt : FloatFormat} (value : Model fmt)
    (mode : IEEERoundingMode) : IEEEOutcome fmt :=
  match exactValue value with
  | .finite exact =>
      let coefficient := roundDyadicToInt mode exact
      let rounded :=
        if coefficient == 0 then
          zero fmt exact.negative
        else
          Directed.roundDyadic fmt mode (Numerics.Dyadic.ofScaledInt coefficient 0)
      let overflow :=
        if fmt.isIEEE && decide (fmt.fracWidth + fmt.exponentBias ≤ fmt.maxFiniteExpField) then
          false
        else
          -- The overflow indicator of `dyadicRoundingStatus` (`dyadicRoundingStatus_overflow`),
          -- read without decoding the delivery or testing inexactness and tininess.
          dyadicRoundingOverflows fmt mode (Numerics.Dyadic.ofScaledInt coefficient 0) ||
            (!isFinite rounded && isInfinite rounded)
      { value := rounded
        status := { overflow, inexact := !dyadicIsIntegral exact }
        ternary := dyadicTernary exact rounded }
  | .infinity _ => outcomeWithInvalid value false
  | .nan _ signaling _ => outcomeWithInvalid (quietNaN value) signaling

/--
The outcome of `roundToIntegral` for the finite input with exact value `exact`, from a dyadic
`integer` that rounds and overflows in `mode` like the integer that `exact` rounds to.
-/
@[inline] def integralOutcome (fmt : FloatFormat) (mode : IEEERoundingMode)
    (exact integer : Numerics.Dyadic) : IEEEOutcome fmt :=
  let rounded :=
    if integer.significand == 0 then
      zero fmt exact.negative
    else
      Directed.roundDyadic fmt mode integer
  let overflow :=
    if fmt.isIEEE && decide (fmt.fracWidth + fmt.exponentBias ≤ fmt.maxFiniteExpField) then
      false
    else
      dyadicRoundingOverflows fmt mode integer || (!isFinite rounded && isInfinite rounded)
  { value := rounded
    status := { overflow, inexact := !dyadicIsIntegral exact }
    ternary := dyadicTernary exact rounded }

/--
`roundToIntegral` as compiled code runs it, with one decoding of the input. A finite nonzero input
whose exponent is not negative is an integer already. It is rounded as the dyadic of the same value
whose significand is shifted left by at most `fracWidth + 2` places, with the rest of the exponent
kept, so no integer as wide as the exponent is built: that dyadic rounds and overflows like the
integer (`roundDyadic_shiftRightJam`, `dyadicRoundingOverflows_shiftRightJam`). Every other finite
input is rounded to an integer by `roundDyadicToInt`, which only shifts right. Each of the two
cases ends in its own copy of `integralOutcome`, the rest of the body of `roundToIntegral`, so
`Internal.Value.roundToIntegral`, which inlines it, computes neither flags nor the ternary value.
-/
@[specialize fmt] def roundToIntegralBounded {fmt : FloatFormat} (value : Model fmt)
    (mode : IEEERoundingMode) : IEEEOutcome fmt :=
  match exactValue value with
  | .finite exact =>
      match exact.exponent with
      | .ofNat shift =>
          integralOutcome fmt mode exact
            (if exact.significand == 0 then
              Numerics.Dyadic.ofScaledInt 0 0
            else
              let discard := shift - (fmt.fracWidth + 2)
              { negative := exact.negative
                significand := exact.significand <<< (shift - discard)
                exponent := discard })
      | .negSucc _ =>
          integralOutcome fmt mode exact
            (Numerics.Dyadic.ofScaledInt (roundDyadicToInt mode exact) 0)
  | .infinity _ => outcomeWithInvalid value false
  | .nan _ signaling _ => outcomeWithInvalid (quietNaN value) signaling

/-- Compiled integral rounding rounds a nonnegative exponent without building the integer. -/
@[csimp] theorem roundToIntegral_eq_roundToIntegralBounded :
    @roundToIntegral = @roundToIntegralBounded := by
  funext fmt value mode
  unfold roundToIntegral roundToIntegralBounded integralOutcome
  have hcoefficient (coefficient : Int) :
      ((Numerics.Dyadic.ofScaledInt coefficient 0).significand == 0) = (coefficient == 0) := by
    simp [Numerics.Dyadic.ofScaledInt]
  cases exactValue value with
  | infinity _ => rfl
  | nan _ _ _ => rfl
  | finite exact =>
      dsimp only
      cases hshift : exact.exponent with
      | negSucc _ => simp only [hcoefficient]
      | ofNat shift =>
          by_cases hzero : exact.significand = 0
          · have hrounded : roundDyadicToInt mode exact = 0 := by
              simp [roundDyadicToInt, hzero]
            simp only [hzero, beq_self_eq_true, ite_true, hrounded, hcoefficient]
          have hsignificand : (exact.significand == 0) = false := by simpa using hzero
          have hmagnitude : exact.significand <<< shift ≠ 0 := by
            simpa [Nat.shiftLeft_eq] using hzero
          have hcoefficientShift : roundDyadicToInt mode exact =
              if exact.negative then -Int.ofNat (exact.significand <<< shift)
              else Int.ofNat (exact.significand <<< shift) := by
            simp only [roundDyadicToInt, hsignificand, Bool.false_eq_true, ite_false, hshift]
            rfl
          have hscaled : Numerics.Dyadic.ofScaledInt (roundDyadicToInt mode exact) 0 =
              { negative := exact.negative, significand := exact.significand <<< shift
                exponent := 0 } := by
            rw [hcoefficientShift]
            generalize exact.significand <<< shift = magnitude at hmagnitude ⊢
            cases exact.negative <;>
              simp [Numerics.Dyadic.ofScaledInt, Nat.pos_of_ne_zero hmagnitude]
          have hnonzero : (roundDyadicToInt mode exact == 0) = false := by
            rw [hcoefficientShift]
            generalize exact.significand <<< shift = magnitude at hmagnitude ⊢
            cases exact.negative <;> simp [hmagnitude]
          have hbounded : (exact.significand <<< (shift - (shift - (fmt.fracWidth + 2))) == 0) =
              false := by
            simpa [Nat.shiftLeft_eq] using hzero
          -- The bounded dyadic is the sticky fold of the integer, with nothing discarded.
          have hfold :
              ({ negative := exact.negative
                 significand := exact.significand <<< (shift - (shift - (fmt.fracWidth + 2)))
                 exponent := ((shift - (fmt.fracWidth + 2) : Nat) : Int) } : Numerics.Dyadic) =
                { negative := exact.negative
                  significand := Numerics.shiftRightJam (exact.significand <<< shift)
                    (shift - (fmt.fracWidth + 2))
                  exponent := 0 + ((shift - (fmt.fracWidth + 2) : Nat) : Int) } := by
            generalize hdiscard : shift - (fmt.fracWidth + 2) = discard
            obtain ⟨kept, rfl⟩ : ∃ kept, shift = kept + discard := ⟨shift - discard, by omega⟩
            have hjam : Numerics.shiftRightJam (exact.significand <<< (kept + discard)) discard =
                exact.significand <<< kept := by
              have hsplit : exact.significand <<< (kept + discard) =
                  exact.significand <<< kept * 2 ^ discard := by
                rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_add, Nat.mul_assoc]
              rw [Numerics.shiftRightJam_eq_of_mod_eq_zero _ _
                  (by rw [hsplit]; exact Nat.mul_mod_left _ _),
                hsplit, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
            rw [hjam, Int.zero_add, Nat.add_sub_cancel]
          have hlog : (exact.significand <<< shift).log2 = exact.significand.log2 + shift :=
            Nat.log2_shiftLeft_of_ne_zero _ _ hzero
          simp only [hsignificand, Bool.false_eq_true, ite_false, hbounded, hnonzero, hscaled]
          by_cases hdiscard : shift - (fmt.fracWidth + 2) = 0
          · simp only [hdiscard, Nat.sub_zero, Nat.cast_zero]
          · have hleading : shift - (fmt.fracWidth + 2) + fmt.fracWidth + 2 ≤
                (exact.significand <<< shift).log2 := by omega
            simp only [hfold, Directed.roundDyadic_shiftRightJam fmt mode _ _ _ _ hleading,
              dyadicRoundingOverflows_shiftRightJam fmt mode _ _ _ _ (by omega)]

/--
Multiply a value by `2^n`, round once, and report exception flags (IEEE 754 (C23 draft N3220 Annex
F.3, Table F.2) `scaleB`), the kernel
of `Model.scale value n (mode := mode) (status := true)`.

Scaling changes the exact dyadic exponent without constructing `2^n`, and the shared rounder
then applies the destination format and rounding direction. The ternary value compares the
delivered value with the exact scaled dyadic.
-/
@[specialize fmt] def scale {fmt : FloatFormat} (value : Model fmt) (n : Int)
    (mode : IEEERoundingMode) : IEEEOutcome fmt :=
  match exactValue value with
  | .finite exact =>
      let scaled : Numerics.Dyadic := { exact with exponent := exact.exponent + n }
      let rounded := Directed.roundDyadic fmt mode scaled
      Model.dyadicRoundingOutcome fmt mode scaled rounded
  | .infinity _ => outcomeWithInvalid value false
  | .nan _ signaling _ => outcomeWithInvalid (quietNaN value) signaling

end Internal.Status

namespace Internal.Value

/--
The value of `Status.roundToIntegral`, the kernel of `Model.roundToIntegral value (mode := mode)`.
The status body is inlined here, so the compiled kernel computes neither flags nor the ternary
value.
-/
@[specialize fmt] def roundToIntegral {fmt : FloatFormat} (value : Model fmt)
    (mode : IEEERoundingMode) : Model fmt :=
  (inline (Status.roundToIntegral value mode)).value

/--
The value of `Status.scale`, the kernel of `Model.scale value n (mode := mode)`, with the status
body inlined as in `Internal.Value.roundToIntegral`.
-/
@[specialize fmt] def scale {fmt : FloatFormat} (value : Model fmt) (n : Int)
    (mode : IEEERoundingMode) : Model fmt :=
  (inline (Status.scale value n mode)).value

end Internal.Value

/--
IEEE 754-2019 §5.9 integral rounding in `mode` (nearest-even by default).

The value is `roundToIntegral`: the input rounded to an integer and encoded in the same
direction. With `status := true` the result is the `IEEEOutcome` of `roundToIntegralExact`: a
signaling NaN raises `invalid` and a fractional finite input raises `inexact`, and the ternary
value compares the delivered value with the input.
-/
@[macro_inline] def roundToIntegral {fmt : FloatFormat} (value : Model fmt)
    (mode : IEEERoundingMode := .nearest) (status : Bool := false) :
    match status with
    | true => IEEEOutcome fmt
    | false => Model fmt :=
  match status with
  | true => Internal.Status.roundToIntegral value mode
  | false => Internal.Value.roundToIntegral value mode

/--
Multiply by `2^n` and round once in `mode` (nearest-even by default), IEEE 754 (C23 draft N3220
Annex F.3, Table F.2) `scaleB`. With
`status := true` the result is the `IEEEOutcome` carrying the exception flags and the ternary
value.
-/
@[macro_inline] def scale {fmt : FloatFormat} (value : Model fmt) (n : Int)
    (mode : IEEERoundingMode := .nearest) (status : Bool := false) :
    match status with
    | true => IEEEOutcome fmt
    | false => Model fmt :=
  match status with
  | true => Internal.Status.scale value n mode
  | false => Internal.Value.scale value n mode

/-- Integer result and default exception indicators for IEEE `logB`. -/
structure IntegerExponentOutcome where
  /-- Exact leading exponent, or a format-dependent exceptional sentinel. -/
  value : Int
  /-- Exceptional integer results signal invalid, and finite nonzero inputs raise no flags. -/
  status : Numerics.IEEEStatus := {}
  deriving DecidableEq, Repr

/-- The IEEE integer `logB` exceptional-result bound `emax + p - 1`. -/
def logBBound (fmt : FloatFormat) : Int :=
  fmt.maxNormalExponent + fmt.fracWidth

/--
Exceptional integer outside the finite exponent range and the IEEE `logB` bound
(`abs_logBInt_lt_logBSentinel`, `logBSentinel_outside_logBBound`).
-/
def logBSentinel (fmt : FloatFormat) : Int :=
  2 * max (max |fmt.minSubnormalExponent| |fmt.maxNormalExponent|) |logBBound fmt| + 1

/--
Exact IEEE 754-2019 §5.3.3 `logB` with an unbounded integer result format.

For nonzero finite `±m * 2^e`, return `floor(log₂ m) + e` with clear status. Zero returns
the negative exceptional sentinel, and infinity and either kind of NaN return the positive one.
All exceptional integer results signal `invalid`, as required for an integer `logBFormat`.
No rounding of the exponent occurs, including for low-precision source descriptors.
-/
def logBInt {fmt : FloatFormat} (value : Model fmt) : IntegerExponentOutcome :=
  match exactValue value with
  | .finite exact =>
      if exact.significand == 0 then
        { value := -logBSentinel fmt, status := { invalid := true } }
      else
        { value := Int.ofNat exact.significand.log2 + exact.exponent }
  | .infinity _ | .nan _ _ _ =>
      { value := logBSentinel fmt, status := { invalid := true } }

namespace Internal.Status

/--
Return the leading binary exponent rounded into the same format, with exception flags, the kernel
of `Model.logB value (status := true)`.

This convenience operation uses nearest-even. It agrees with floating-result IEEE `logB`
only when the source format can represent the exponent, and `logBInt` provides the
exact integer-result operation for every descriptor.

For a nonzero finite dyadic `±m * 2^e` with `m > 0`, the exact result is `floor(log₂ m) + e`.
Either infinity returns `nativeOverflow fmt false`, the format's positive overflow value. NaNs are
quiet-propagated, with `invalid` raised only for a signaling NaN.

Zero returns `nativeOverflow fmt true` and raises `divideByZero`, following IEEE 754-2019 §5.3.3.
What that value is depends on the encoding:

* IEEE encodings deliver negative infinity, as the standard specifies.
* `finiteMaxNaN` and `finiteUnsignedZero` (FNUZ) return their NaN word with the same `divideByZero`
  flag for the zero input.
* `finite` (signed zero, no NaN) saturates to the most negative finite value.

The ternary value compares the delivered value with the exact exponent, so a low-precision
format that rounds the exponent reports the direction: in `ieee 5 1` the exponent `13` of `2^13`
is delivered as `12` with `.lt`. The exact infinities of zero and infinite inputs use
`exactInfinityTernary`, which is `.eq` for IEEE encodings and records the saturated or NaN
replacement elsewhere.
-/
@[specialize fmt] def logB {fmt : FloatFormat} (value : Model fmt) :
    IEEEOutcome fmt :=
  match exactValue value with
  | .finite exact =>
      if exact.significand == 0 then
        let result := nativeOverflow fmt true
        { value := result
          status := { divideByZero := true }
          ternary := exactInfinityTernary true result }
      else
        let exponent := Int.ofNat exact.significand.log2 + exact.exponent
        let exactResult := Numerics.Dyadic.ofScaledInt exponent 0
        let rounded := Model.roundDyadic fmt exactResult
        Model.dyadicRoundingOutcome fmt .nearest exactResult rounded
  | .infinity _ =>
      let result := nativeOverflow fmt false
      { value := result
        status := .clear
        ternary := exactInfinityTernary false result }
  | .nan _ signaling _ =>
      { value := quietNaN value
        status := { invalid := signaling }
        ternary := .eq }

end Internal.Status

/--
The value of `Status.logB`, the kernel of `Model.logB value`, with the status
body inlined as in `Internal.Value.roundToIntegral`.
-/
@[specialize fmt] def Internal.Value.logB {fmt : FloatFormat} (value : Model fmt) :
    Model fmt :=
  (inline (Internal.Status.logB value)).value

/--
Leading binary exponent rounded into the source format, always to nearest-even.
`logBInt` is the exact integer version. With `status := true` the result is the
`IEEEOutcome` carrying the exception flags and the ternary value.
-/
@[macro_inline] def logB {fmt : FloatFormat} (value : Model fmt)
    (status : Bool := false) :
    match status with
    | true => IEEEOutcome fmt
    | false => Model fmt :=
  match status with
  | true => Internal.Status.logB value
  | false => Internal.Value.logB value

/-!
## Status of the quiet operations

`nextUp`, `nextDown`, `minimumNumber` and `maximumNumber` compute exact results without a status.
But IEEE 754-2019 §5.3.1 and §9.6 require a signaling NaN operand to raise `invalid`, so with
`status := true` each operation adds that indicator and changes nothing else. The results are
exact, so the ternary value is `.eq`.
-/

/--
IEEE 754-2019 §5.3.1 `nextUp`: the least value of the format greater than `x`. `+∞` and a quiet
NaN are returned unchanged, a signaling NaN gives its quiet NaN, and a format without an infinity
keeps its largest finite value. With `status := true` the result is the `IEEEOutcome`, with
`invalid` set if `x` is a signaling NaN and clear otherwise.
-/
@[macro_inline] def nextUp {fmt : FloatFormat} (x : Model fmt) (status : Bool := false) :
    match status with
    | true => IEEEOutcome fmt
    | false => Model fmt :=
  match status with
  | true => outcomeWithInvalid (Internal.Value.nextUp x) (isSignaling x)
  | false => Internal.Value.nextUp x

/--
IEEE 754-2019 §5.3.1 `nextDown`: the greatest value of the format less than `x`. `-∞` and a quiet
NaN are returned unchanged, a signaling NaN gives its quiet NaN, and a format without an infinity
keeps its most negative finite value. With `status := true` the result is the `IEEEOutcome`, with
`invalid` set if `x` is a signaling NaN and clear otherwise.
-/
@[macro_inline] def nextDown {fmt : FloatFormat} (x : Model fmt) (status : Bool := false) :
    match status with
    | true => IEEEOutcome fmt
    | false => Model fmt :=
  match status with
  | true => outcomeWithInvalid (Internal.Value.nextDown x) (isSignaling x)
  | false => Internal.Value.nextDown x

/--
IEEE 754-2019 §9.6 `minimumNumber`. With `status := true` the result is the `IEEEOutcome`: a
signaling NaN raises `invalid`, including when the other operand is a number and supplies the
result.
-/
@[macro_inline] def minimumNumber {fmt : FloatFormat} (x y : Model fmt)
    (status : Bool := false) :
    match status with
    | true => IEEEOutcome fmt
    | false => Model fmt :=
  match status with
  | true => outcomeWithInvalid (Internal.Value.minimumNumber x y) (isSignaling x || isSignaling y)
  | false => Internal.Value.minimumNumber x y

/--
IEEE 754-2019 §9.6 `maximumNumber`. With `status := true` the result is the `IEEEOutcome`: a
signaling NaN raises `invalid`, including when the other operand is a number and supplies the
result.
-/
@[macro_inline] def maximumNumber {fmt : FloatFormat} (x y : Model fmt)
    (status : Bool := false) :
    match status with
    | true => IEEEOutcome fmt
    | false => Model fmt :=
  match status with
  | true => outcomeWithInvalid (Internal.Value.maximumNumber x y) (isSignaling x || isSignaling y)
  | false => Internal.Value.maximumNumber x y

/-! ## Integral rounding by the names of the standard -/

ieee_by_direction "IEEE 754-2019 §5.3.1" roundToIntegral {fmt : FloatFormat}
    (value : Model fmt) : Model fmt := fun mode => roundToIntegral value (mode := mode)

/--
IEEE 754-2019 §5.3.1 `roundToIntegralExact`: `roundToIntegral` in the direction `mode`, the
rounding-direction attribute (nearest-even by default), with its flags: `inexact` is raised
when the operand is finite and not an integer, which in the IEEE encoding is when the result
differs from the finite operand. A format that cannot hold the rounded integer delivers its
overflow result and raises `overflow` as well: a saturating format can return its own
fractional operand, and `1.75` in `FloatFormat.custom 2 2 3 .finiteUnsignedZero` rounds to `2`,
whose overflow result is that format's NaN. A NaN operand never raises `inexact`; a signaling
one raises `invalid` and is quieted, which changes its encoding.
-/
@[inline] def roundToIntegralExact {fmt : FloatFormat} (value : Model fmt)
    (mode : IEEERoundingMode := .nearest) : IEEEOutcome fmt :=
  roundToIntegral value mode (status := true)

end Model
end FloatLib.Floats.Formats.BinaryInterchange
