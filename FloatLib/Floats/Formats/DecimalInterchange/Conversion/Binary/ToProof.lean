/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/
module

public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Bounds
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.RoundingSemantics.Executable
public import FloatLib.Floats.Formats.DecimalInterchange.Conversion.Binary.NearestAwayProof

import FloatLib.Floats.Formats.BinaryInterchange.Status.Proof

/-!
# Decimal-to-binary conversion contracts

Going from decimal to binary, a finite input is evaluated as an exact rational, so its cohort makes
no difference. Nearest-even conversion refines binary rounded-real semantics, and nearest-away
conversion has the integer-grid semantics proved in `NearestAwayProof`.

The directed conversions inherit the extended-real enclosure bounds of the binary kernels, overflow
to infinity included, and we state only that half of the directed contract. An infinite result
would meet these bounds too. So they don't give you the nearest-in-direction property or exactness
on a representable input, and neither is proved here.

The exception theorems state the overflow and tininess predicates, and they tell exponent overflow
apart from an inexact result at the largest finite value.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange.Conversion

open FloatLib.Floats.Formats BinaryInterchange

/-- Signed natural quotient semantics agree with the exact rational input. -/
theorem signedScaledRatToReal_eq_rat (s : Bool) {x : ℚ} (hx : 0 ≤ x) :
    Model.signedScaledRatToReal s x.num.natAbs x.den 0 =
      if s then -(x : ℝ) else x := by
  simp only [Model.signedScaledRatToReal, Model.scaledRatToReal, Flocq.bpow,
    zpow_zero, mul_one, ← rat_cast_eq_unsigned_div hx]

/-- On a nonnegative magnitude the decimal and binary ternary comparisons agree for every word,
including their common sign convention when the word is not finite. -/
theorem binaryTernary_eq_rationalTernaryScaled (fmt : FloatFormat) (s : Bool) {x : ℚ}
    (hx : 0 ≤ x) (rounded : Model fmt) :
    binaryTernary fmt s x rounded = Model.rationalTernaryScaled s x.num.natAbs x.den 0 rounded := by
  unfold binaryTernary
  cases hvalue : Model.toRat? rounded with
  | none =>
    have hfinite : Model.isFinite rounded = false := by
      rw [← Model.Algebraic.toRat?_isSome_eq_isFinite, hvalue]
      rfl
    exact (Model.rationalTernaryScaled_of_isFinite_eq_false _ _ _ _ hfinite).symm
  | some value =>
    rw [Model.rationalTernaryScaled_eq_compare _ _ _ _ x.den_nz
      (Model.Algebraic.isFinite_of_toRat?_eq_some hvalue),
      Model.Algebraic.toReal_of_toRat?_eq_some hvalue, signedScaledRatToReal_eq_rat s hx]
    cases s
    · change compare value x = compare (value : ℝ) (x : ℝ)
      simpa only [cmp_eq_compare] using ((Rat.cast_strictMono (K := ℝ)).cmp_map_eq value x).symm
    · change compare value (-x) = compare (value : ℝ) (-(x : ℝ))
      rw [← Rat.cast_neg]
      simpa only [cmp_eq_compare] using ((Rat.cast_strictMono (K := ℝ)).cmp_map_eq value (-x)).symm

/-- All five conversion modes use the IEEE decision for rounding a magnitude away from zero. -/
theorem binaryRoundsAway_eq_roundsAwayFromZero (mode : RoundingMode) (s : Bool) :
    binaryRoundsAway mode s = mode.toIEEE.roundsAwayFromZero s := by
  cases mode <;> rfl

/-- On a nonnegative magnitude, both tests for tininess use the same boundary in every mode. -/
theorem binaryTiny_eq_rationalIsTinyAfterRoundingScaled (fmt : FloatFormat) (mode : RoundingMode)
    (s : Bool) {x : ℚ} (hx : 0 ≤ x) (rounded : Model fmt) :
    binaryTiny fmt mode s x rounded =
      Model.rationalIsTinyAfterRoundingScaled fmt mode.toIEEE s x.num.natAbs x.den 0 rounded := by
  have hvalue : Model.scaledRatToReal x.num.natAbs x.den 0 = (x : ℝ) := by
    simpa only [Model.signedScaledRatToReal, Bool.false_eq_true, ite_false] using
      signedScaledRatToReal_eq_rat false hx
  apply Bool.eq_iff_iff.mpr
  rw [Model.rationalIsTinyAfterRoundingScaled_eq_true_iff _ _ _ _ _ _ _ x.den_nz, hvalue]
  simp only [← Numerics.Dyadic.cast_toRat, Rat.cast_lt, Rat.cast_le]
  cases htiny : Model.isTinyAfterRounding rounded <;> cases mode <;> cases s <;>
    simp [binaryTiny, htiny, binaryRoundsAway_eq_roundsAwayFromZero, RoundingMode.toIEEE,
      Model.IEEERoundingMode.roundsAwayFromZero]

/-- The source cohort affects neither the rounded binary value, its flags, nor its ternary value. -/
theorem toBinary_eq_of_magnitude_eq (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    (mode : RoundingMode) (s : Bool) (c₁ c₂ : Nat) (q₁ q₂ : Int)
    (h : (c₁ : ℚ) * (10 : ℚ) ^ q₁ = (c₂ : ℚ) * (10 : ℚ) ^ q₂) :
    toBinary fmt hfmt mode (.finite s c₁ q₁) =
      toBinary fmt hfmt mode (.finite s c₂ q₂) := by
  simp only [toBinary, h]

/-- An infinity delivers `infinityOrMaxFinite` of its sign and raises no exception.
`toBinary_infinity_value` shows that this is the infinity of the same sign. -/
@[simp] theorem toBinary_infinity (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    (mode : RoundingMode) (s : Bool) :
    toBinary fmt hfmt mode (.infinity s) =
      { value := Model.infinityOrMaxFinite fmt s, status := {}, ternary := .eq } := rfl

/-- Under the IEEE destination that `toBinary` requires, an infinity keeps its sign. -/
theorem toBinary_infinity_value (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    (mode : RoundingMode) (s : Bool) :
    (toBinary fmt hfmt mode (.infinity s)).value =
      if s then Model.negInf fmt else Model.posInf fmt := by
  have hencoding := ((FloatFormat.isIEEE_eq_true_iff fmt).mp hfmt).1
  simp [Model.infinityOrMaxFinite, hencoding]

/-- A signaling NaN raises invalid and a quiet NaN does not. Both deliver the quiet NaN
of `binaryNaN` and raise no other flag. -/
@[simp] theorem toBinary_nan (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    (mode : RoundingMode) (s signaling : Bool) (payload : Nat) :
    toBinary fmt hfmt mode (.nan s signaling payload) =
      { value := binaryNaN fmt s payload, status := { invalid := signaling }, ternary := .eq } :=
    rfl

/-- Zero magnitude rounds to the binary zero of sign `s` in every mode, for every binary format. -/
@[simp] theorem roundBinaryMagnitude_zero (fmt : FloatFormat)
    (mode : RoundingMode) (s : Bool) :
    roundBinaryMagnitude fmt mode s 0 = Model.zero fmt s := by
  by_cases hfmt : fmt.isIEEE = true
  swap
  · cases mode <;>
      simp [roundBinaryMagnitude, Model.Internal.Directed.roundRat,
        Model.Internal.Directed.roundRatScaled,
        Model.roundRatMagnitudeDirectedScaled, binaryNearestAwayDyadic,
        RoundingMode.roundMagnitude, Model.roundDyadic, hfmt, Model.roundDyadicGeneral]
  cases mode <;>
    norm_num [roundBinaryMagnitude, Model.Internal.Directed.roundRat,
      Model.Internal.Directed.roundRatScaled,
      Model.roundRatMagnitudeDirectedScaled, binaryNearestAwayDyadic,
      RoundingMode.roundMagnitude, RoundingMode.increment, Model.roundDyadic, hfmt,
      Model.ieeeRoundDyadic, Model.zero]
  cases s <;> simp [Model.modelSign, ← Model.negZero_eq_ofModel_zero,
    ← Model.posZero_eq_ofModel_zero]

/-- Finite nearest-even rational conversion equals binary rounded-real semantics. -/
theorem roundBinaryMagnitude_nearest_eq (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    (s : Bool) {x : ℚ} (hx : 0 ≤ x)
    (hfinite : Model.isFinite (roundBinaryMagnitude fmt .nearest s x) = true) :
    Model.toReal (roundBinaryMagnitude fmt .nearest s x) =
      Model.roundAt fmt (if s then -(x : ℝ) else x) := by
  by_cases hz : x = 0
  · subst x
    rw [roundBinaryMagnitude_zero fmt]
    simp
  change Model.toReal (Model.roundRatScaled fmt s x.num.natAbs x.den 0) = _
  rw [Model.toReal_roundRatScaled_eq_roundAt fmt s _ _ 0 hfmt hfinite,
    signedScaledRatToReal_eq_rat s hx]

/-- Nearest-even conversion of a finite decimal input is one binary rounding of its value,
provided the delivered result is finite. -/
theorem toBinary_nearest_eq (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    (s : Bool) (c : Nat) (q : Int)
    (hfinite : Model.isFinite
      (toBinary fmt hfmt .nearest (.finite s c q)).value = true) :
    Model.toReal (toBinary fmt hfmt .nearest (.finite s c q)).value =
      Model.roundAt fmt ((Datum.finiteValue s c q : ℚ) : ℝ) := by
  have h := roundBinaryMagnitude_nearest_eq fmt hfmt s
    (by positivity : (0 : ℚ) ≤ c * (10 : ℚ) ^ q) hfinite
  cases s <;> simpa [toBinary, Datum.finiteValue] using h

/-- Nearest-away conversion of a finite decimal input with a finite result delivers its
rounded dyadic on the destination grid, so the encoder adds no second rounding. -/
theorem toBinary_nearestAway_eq (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    (s : Bool) (c : Nat) (q : Int)
    (hfinite : Model.isFinite
      (toBinary fmt hfmt .nearestAway (.finite s c q)).value = true) :
    Model.toReal (toBinary fmt hfmt .nearestAway (.finite s c q)).value =
      (binaryNearestAwayDyadic fmt s ((c : ℚ) * (10 : ℚ) ^ q)).toReal :=
  roundBinaryMagnitude_nearestAway_eq fmt hfmt s (by positivity) hfinite

/-- Upward rational conversion encloses the exact input, including an infinite result. -/
theorem le_roundBinaryMagnitude_up (fmt : FloatFormat)
    (hfmt : fmt.isIEEE = true) (s : Bool) {x : ℚ} (hx : 0 ≤ x) :
    (((if s then -(x : ℝ) else (x : ℝ)) : ℝ) : EReal) ≤
      Model.toEReal (roundBinaryMagnitude fmt .up s x) := by
  have h := Model.le_toEReal_roundRatUp fmt s x.num.natAbs x.den hfmt x.den_nz
  rwa [signedScaledRatToReal_eq_rat s hx] at h

/-- Downward rational conversion encloses the exact input, including an infinite result. -/
theorem roundBinaryMagnitude_down_le (fmt : FloatFormat)
    (hfmt : fmt.isIEEE = true) (s : Bool) {x : ℚ} (hx : 0 ≤ x) :
    Model.toEReal (roundBinaryMagnitude fmt .down s x) ≤
      (((if s then -(x : ℝ) else (x : ℝ)) : ℝ) : EReal) := by
  have h := Model.toEReal_roundRatDown_le fmt s x.num.natAbs x.den hfmt x.den_nz
  rwa [signedScaledRatToReal_eq_rat s hx] at h

/-- Conversion toward positive infinity gives an extended-real upper bound of the input. This is
the enclosure half of the directed contract, and minimality is not stated. -/
theorem le_toBinary_up (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    (s : Bool) (c : Nat) (q : Int) :
    (((Datum.finiteValue s c q : ℚ) : ℝ) : EReal) ≤
      Model.toEReal (toBinary fmt hfmt .up (.finite s c q)).value := by
  have h := le_roundBinaryMagnitude_up fmt hfmt s
    (by positivity : (0 : ℚ) ≤ c * (10 : ℚ) ^ q)
  cases s <;> simpa [toBinary, Datum.finiteValue] using h

/-- Conversion toward negative infinity gives an extended-real lower bound of the input. This is
the enclosure half of the directed contract, and maximality is not stated. -/
theorem toBinary_down_le (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    (s : Bool) (c : Nat) (q : Int) :
    Model.toEReal (toBinary fmt hfmt .down (.finite s c q)).value ≤
      (((Datum.finiteValue s c q : ℚ) : ℝ) : EReal) := by
  have h := roundBinaryMagnitude_down_le fmt hfmt s
    (by positivity : (0 : ℚ) ≤ c * (10 : ℚ) ^ q)
  cases s <;> simpa [toBinary, Datum.finiteValue] using h

/-- A positive decimal input rounded toward zero does not increase. Like the other directed
conversions, only this enclosure is stated. -/
theorem toBinary_towardZero_positive_le (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    (c : Nat) (q : Int) :
    Model.toEReal (toBinary fmt hfmt .towardZero (.finite false c q)).value ≤
      (((Datum.finiteValue false c q : ℚ) : ℝ) : EReal) := by
  simpa only [toBinary, roundBinaryMagnitude, Model.Internal.Directed.roundRat,
    Model.Internal.Directed.roundRatScaled] using toBinary_down_le fmt hfmt false c q

/-- A negative decimal input rounded toward zero does not decrease. Like the other directed
conversions, only this enclosure is stated. -/
theorem le_toBinary_towardZero_negative (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    (c : Nat) (q : Int) :
    (((Datum.finiteValue true c q : ℚ) : ℝ) : EReal) ≤
      Model.toEReal (toBinary fmt hfmt .towardZero (.finite true c q)).value := by
  simpa only [toBinary, roundBinaryMagnitude, Model.Internal.Directed.roundRat,
    Model.Internal.Directed.roundRatScaled, Bool.not_true] using
      le_toBinary_up fmt hfmt true c q

/-- A finite decimal input cannot raise invalid during numeric conversion. -/
@[simp] theorem toBinary_finite_invalid (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    (mode : RoundingMode) (s : Bool) (c : Nat) (q : Int) :
    (toBinary fmt hfmt mode (.finite s c q)).status.invalid = false := rfl

/-- Numeric conversion cannot raise division-by-zero. -/
@[simp] theorem toBinary_divideByZero (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    (mode : RoundingMode) (x : Datum) :
    (toBinary fmt hfmt mode x).status.divideByZero = false := by cases x <;> rfl

/-- The finite conversion path raises overflow if and only if `binaryOverflow`, the mode's rational
boundary test, holds. -/
theorem toBinary_overflow_iff (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    (mode : RoundingMode) (s : Bool) (c : Nat) (q : Int) :
    (toBinary fmt hfmt mode (.finite s c q)).status.overflow = true ↔
      binaryOverflow fmt mode s ((c : ℚ) * (10 : ℚ) ^ q) = true := Iff.rfl

/-- Inexact means exponent overflow or a changed exact rational value. -/
theorem toBinary_inexact_iff (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    (mode : RoundingMode) (s : Bool) (c : Nat) (q : Int) :
    (toBinary fmt hfmt mode (.finite s c q)).status.inexact = true ↔
      (toBinary fmt hfmt mode (.finite s c q)).status.overflow = true ∨
      Model.toRat? (toBinary fmt hfmt mode (.finite s c q)).value ≠
        some (Datum.finiteValue s c q) := by
  cases s <;> simp [toBinary, binaryStatus, Datum.finiteValue]

/-- Underflow is an inexact tiny result without exponent overflow. Tininess is measured
after rounding to the destination precision with an unbounded exponent range. -/
theorem toBinary_underflow_iff (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    (mode : RoundingMode) (s : Bool) (c : Nat) (q : Int) :
    (toBinary fmt hfmt mode (.finite s c q)).status.underflow = true ↔
      (toBinary fmt hfmt mode (.finite s c q)).status.overflow = false ∧
      binaryTiny fmt mode s ((c : ℚ) * (10 : ℚ) ^ q)
        (toBinary fmt hfmt mode (.finite s c q)).value = true ∧
      (toBinary fmt hfmt mode (.finite s c q)).status.inexact = true := by
  simp [toBinary, binaryStatus, and_assoc]

/-- The ternary value compares the delivered word with the exact finite decimal input by the
binary scaled-rational rule, including when the word is infinite. -/
theorem toBinary_ternary_eq_rationalTernaryScaled (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    (mode : RoundingMode) (s : Bool) (c : Nat) (q : Int) :
    let magnitude := (c : ℚ) * (10 : ℚ) ^ q
    let result := toBinary fmt hfmt mode (.finite s c q)
    result.ternary = Model.rationalTernaryScaled s magnitude.num.natAbs magnitude.den 0
      result.value := by
  exact binaryTernary_eq_rationalTernaryScaled fmt s (x := (c : ℚ) * (10 : ℚ) ^ q)
    (by positivity) _

/-- A finite decimal input underflows precisely when overflow is clear, the binary scaled-rational
test detects tininess, and the delivered word does not represent the exact input. -/
theorem toBinary_underflow_iff_rationalIsTinyAfterRoundingScaled (fmt : FloatFormat)
    (hfmt : fmt.isIEEE = true) (mode : RoundingMode) (s : Bool) (c : Nat) (q : Int) :
    let magnitude := (c : ℚ) * (10 : ℚ) ^ q
    let result := toBinary fmt hfmt mode (.finite s c q)
    result.status.underflow = true ↔ result.status.overflow = false ∧
      Model.rationalIsTinyAfterRoundingScaled fmt mode.toIEEE s magnitude.num.natAbs
        magnitude.den 0 result.value = true ∧
      Model.toRat? result.value ≠ some (Datum.finiteValue s c q) := by
  dsimp only
  rw [toBinary_underflow_iff, toBinary_inexact_iff,
    binaryTiny_eq_rationalIsTinyAfterRoundingScaled fmt mode s (x := (c : ℚ) * (10 : ℚ) ^ q)
      (by positivity)]
  cases (toBinary fmt hfmt mode (.finite s c q)).status.overflow <;> simp

end FloatLib.Floats.Formats.DecimalInterchange.Conversion
