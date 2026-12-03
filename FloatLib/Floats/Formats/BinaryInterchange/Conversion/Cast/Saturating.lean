/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Negation
public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.NaN
public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Through
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Policy.Overflow
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Policy.ScaledDyadic

import FloatLib.Floats.Formats.BinaryInterchange.KernelPath.Cast

/-!
# Saturating conversion

A conversion can refuse to leave the finite range. CUDA calls it `__NV_SATFINITE` and OCP OFP8
calls it SAT: a value beyond the largest finite one, and an infinity, become the largest finite
value of their sign, and a NaN stays a NaN when the destination has NaNs. An 8-bit reduction
that saturates at every step is built from this conversion.

## Main definitions

* `Model.saturatingCast src dst x`: the cast of `x`, with a result that is not finite replaced
  by the largest finite value of `dst` with the sign of `x`. It takes the rounding direction of
  the cast as `(mode := ...)`, nearest-even by default.

## Main statements

In every rounding direction and for every pair of formats:

* `saturatingCast_eq_cast`, `saturatingCast_eq_maxFinite`, `saturatingCast_of_isInfinite`,
  `saturatingCast_of_isNaN`: the four cases. `isFinite_saturatingCast` and
  `isNaN_saturatingCast`: the result of a number is finite, and the result is a NaN exactly
  when the operand is one, in a destination that has a NaN.
* `saturatingCast_neg`: the conversion is odd on words, with the mirrored direction on the
  right, under the premise of `cast_neg` on the zeros.

To nearest:

* `cast_roundsTo`, `cast_eq_roundDyadic`: a finite cast meets the contract of one rounding in
  every destination encoding, and is the rounding of the operand's exact dyadic value.
* `toReal_saturatingCast`: for a finite operand the result is the grid rounding clipped to the
  finite range, `clampAt dst (roundAt dst (toReal x))`, the value of
  `Block.Rounding.saturating`. `toReal_saturatingCast_mono`: so the conversion is monotone.
* `Policy.roundDyadic_saturating`, `castFinite?_saturating`: the executable quantizer with the
  policy `QuantizationPolicy.saturating` computes this conversion, bit for bit.
* `addFinite?_saturating`, `mulFinite?_saturating`: a saturating sum or product of two
  finite words of a narrow format is the saturating conversion of the sum or product computed
  in a wider format, under the premises of `cast_add_cast` and `cast_mul_cast`.

`Policy.roundRatGeneralOfDenNeZero_overflow_cases` is the fact about the quantizer behind this:
for every rounding rule, two overflow policies either both deliver their overflow word or
deliver one and the same word.

## References

* NVIDIA, *CUDA Math API: FP8 Conversion and Data Movement*, `__NV_SATFINITE`.
* Open Compute Project, *8-bit Floating Point Specification (OFP8), Revision 1.0*, Section 5.2.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Floats.Formats FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics

variable {fmt src dst narrow wide : FloatFormat}

/--
Saturating conversion of `x` from `src` into `dst`, rounded in `mode` (nearest-even by default):
CUDA's `__NV_SATFINITE` and the SAT conversion of OCP OFP8.

It is `cast src dst x mode`, except that a result that is not finite becomes the largest finite
value of `dst` with the sign of `x`. That happens for a finite `x` beyond the range of `dst` and
for an infinity. A NaN is converted as the cast converts it.
-/
def saturatingCast (src dst : FloatFormat) (x : Model src)
    (mode : IEEERoundingMode := .nearest) : Model dst :=
  if isNaN x then cast src dst x mode
  else if isFinite (cast src dst x mode) then cast src dst x mode
  else maxFinite dst (signBit x)

section Cases

variable {x : Model src} {mode : IEEERoundingMode}

/-- A NaN is converted as the cast converts it. -/
theorem saturatingCast_of_isNaN (hx : isNaN x = true) (mode : IEEERoundingMode := .nearest) :
    saturatingCast src dst x mode = cast src dst x mode := by
  simp [saturatingCast, hx]

/-- When the cast is finite, the saturating conversion is the cast. -/
theorem saturatingCast_eq_cast (hfinite : isFinite (cast src dst x mode) = true) :
    saturatingCast src dst x mode = cast src dst x mode := by
  simp [saturatingCast, hfinite]

/-- When the cast of a number is not finite, the saturating conversion is the largest finite
value of the destination with the sign of the number. -/
theorem saturatingCast_eq_maxFinite (hx : isNaN x = false)
    (hfinite : isFinite (cast src dst x mode) = false) :
    saturatingCast src dst x mode = maxFinite dst (signBit x) := by
  simp [saturatingCast, hx, hfinite]

/-- The cast of an infinity is the overflow value of the destination with its sign, in every
direction. -/
theorem cast_of_isInfinite (hx : isInfinite x = true) (mode : IEEERoundingMode := .nearest) :
    cast src dst x mode = nativeOverflow dst (signBit x) := by
  have hnan := isNaN_eq_false_of_isInfinite_eq_true x hx
  have hnearest : Internal.Nearest.cast src dst x = nativeOverflow dst (signBit x) := by
    simp [Internal.Nearest.cast, hnan, hx]
  cases mode <;> simp [cast, Internal.Directed.cast, hnan, hx, hnearest]

/-- An infinity becomes the largest finite value of the destination with its sign. -/
theorem saturatingCast_of_isInfinite (hx : isInfinite x = true)
    (mode : IEEERoundingMode := .nearest) :
    saturatingCast src dst x mode = maxFinite dst (signBit x) := by
  have hnan := isNaN_eq_false_of_isInfinite_eq_true x hx
  cases hfinite : isFinite (cast src dst x mode)
  · exact saturatingCast_eq_maxFinite hnan hfinite
  · rw [saturatingCast_eq_cast hfinite, cast_of_isInfinite hx mode]
    rw [cast_of_isInfinite hx mode, isFinite_nativeOverflow_eq, decide_eq_true_eq] at hfinite
    simp [nativeOverflow, hfinite]

/-- The saturating conversion of a number is finite. -/
theorem isFinite_saturatingCast (hx : isNaN x = false) (mode : IEEERoundingMode := .nearest) :
    isFinite (saturatingCast src dst x mode) = true := by
  cases hfinite : isFinite (cast src dst x mode)
  · rw [saturatingCast_eq_maxFinite hx hfinite]
    exact isFinite_maxFinite dst _
  · rwa [saturatingCast_eq_cast hfinite]

/-- In a destination that has a NaN, the saturating conversion is a NaN exactly when its
operand is one. -/
theorem isNaN_saturatingCast (hdst : dst.encoding ≠ .finite) (x : Model src)
    (mode : IEEERoundingMode := .nearest) :
    isNaN (saturatingCast src dst x mode) = isNaN x := by
  cases hx : isNaN x
  · exact isNaN_eq_false_of_isFinite_eq_true _ (isFinite_saturatingCast hx mode)
  · rw [saturatingCast_of_isNaN hx mode]
    exact isNaN_cast_of_isNaN hdst hx mode

/--
**Saturating conversion is odd on words.** For a number `x`, finite or infinite, the conversion
of `-x` in the direction `mode` is the negation of the conversion of `x` in the mirrored
direction `mode.negate`, which is `mode` itself for the directions that do not prefer a sign.
This holds when the source has two zeros, when the destination has one, and for every `x` that
is not a zero: the zero of a source with one zero is left out when the destination has two, as
in `cast_neg`.
-/
theorem saturatingCast_neg (mode : IEEERoundingMode) (hx : isNaN x = false)
    (hzero : src.supportsSignedZero = true ∨ dst.supportsSignedZero = false ∨
      isZero x = false) :
    saturatingCast src dst (neg x) mode = neg (saturatingCast src dst x mode.negate) := by
  have hsign : isZero x = false → signBit (neg x) = !signBit x := fun h => by simp [hx, h]
  cases hinfinite : isInfinite x
  · have hfinite := isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false x hx hinfinite
    have hcast := cast_neg (dst := dst) mode hfinite hzero
    cases hresult : isFinite (cast src dst x mode.negate)
    · have hnonzero : isZero x = false := by
        by_contra h
        rw [cast_of_isZero mode.negate (by simpa using h),
          isFinite_eq_true_of_isZero_eq_true _ (isZero_zero dst (signBit x))] at hresult
        exact Bool.noConfusion hresult
      rw [saturatingCast_eq_maxFinite hx hresult,
        saturatingCast_eq_maxFinite (by simpa using hx) (by rw [hcast, isFinite_neg, hresult]),
        hsign hnonzero, neg_maxFinite]
    · rw [saturatingCast_eq_cast hresult,
        saturatingCast_eq_cast (by rw [hcast, isFinite_neg, hresult]), hcast]
  · rw [saturatingCast_of_isInfinite hinfinite mode.negate,
      saturatingCast_of_isInfinite (by simpa using hinfinite) mode,
      hsign (isZero_eq_false_of_isInfinite_eq_true x hinfinite), neg_maxFinite]

end Cases

/-! ## To nearest: the value -/

/--
**A finite cast meets the contract of one rounding**, in every destination encoding: in range
it is finite and denotes the nearest-even rounding of the operand, beyond the range it is the
overflow word, and in a destination with signed zeros it keeps the sign bit.
-/
theorem cast_roundsTo {x : Model src} (hx : isFinite x = true) :
    RoundsTo dst .nearest (toReal x) (signBit x) (cast src dst x) := by
  obtain ⟨d, hd⟩ := exists_toDyadic?_of_isFinite hx
  have hreal : d.toReal = toReal x := by rw [toReal_eq, hd]
  cases hwidens : KernelPath.widens src dst
  · rw [KernelPath.cast_of_finite .nearest x d hd hwidens, ← hreal,
      ← sign_eq_signBit_of_toDyadic?_some hd]
    exact roundDyadic_roundsTo dst d
  · obtain ⟨hexp, hbias, hencoding, hfrac⟩ := of_decide_eq_true hwidens
    rw [cast_eq_widenExact_of_compatibleWidening x hexp hbias hencoding hfrac hx]
    have hfinite := isFinite_widenExact x hexp hbias hencoding hfrac hx
    have hvalue := toReal_widenExact x hexp hbias hencoding hfrac hx
    have hround : roundAt dst (toReal x) = toReal x :=
      roundAt_of_genericFormat dst (genericFormat_of_compatibleWidening hbias hfrac
        (toReal_genericFormat_of_isFinite x hx))
    refine ⟨fun _ => ⟨hfinite, hvalue.trans hround.symm⟩, fun hbeyond => ?_,
      fun _ => signBit_widenExact x hexp hbias hencoding hfrac⟩
    have hbound := abs_toReal_le_posMaxFinite_of_isFinite _ hfinite
    rw [hvalue, ← hround] at hbound
    exact absurd hbound (not_le.mpr hbeyond)

/-- The cast of a finite value is the nearest-even rounding of its exact dyadic value, also when
the cast widens field by field. -/
theorem cast_eq_roundDyadic {x : Model src} {d : Numerics.Dyadic}
    (hd : toDyadic? x = some d) : cast src dst x = roundDyadic dst d := by
  have hx := isFinite_eq_true_of_toDyadic?_some hd
  have hcontract := roundDyadic_roundsTo dst d
  rw [show d.toReal = toReal x by rw [toReal_eq, hd], sign_eq_signBit_of_toDyadic?_some hd]
    at hcontract
  exact (cast_roundsTo hx).unique hcontract

/-- A number beyond the finite range clips to the largest finite value of its sign. -/
private theorem clampAt_of_lt_abs {y : ℝ} (hy : toReal (posMaxFinite fmt) < |y|) :
    clampAt fmt y = (if y < 0 then (-1 : ℝ) else 1) * toReal (posMaxFinite fmt) := by
  have hpositive := toReal_posMaxFinite_pos fmt
  unfold clampAt
  rcases lt_or_ge y 0 with hneg | hnonneg
  · rw [abs_of_neg hneg] at hy
    rw [ite_eq_left hneg, min_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonneg hnonneg] at hy
    rw [ite_eq_right (not_lt.mpr hnonneg), min_eq_right hy.le, max_eq_right (by linarith)]
    ring

/-- A word that meets the contract of one nearest rounding, with a result that is not finite
replaced by the largest finite value of the sign, denotes the clipped grid rounding. -/
private theorem toReal_saturate_of_roundsTo {y : ℝ} {sign : Bool} {result : Model fmt}
    (hcontract : RoundsTo fmt .nearest y sign result) (hsign : y ≠ 0 → sign = decide (y < 0)) :
    toReal (if isFinite result then result else maxFinite fmt sign) =
      clampAt fmt (roundAt fmt y) := by
  by_cases hrange : |roundAt fmt y| ≤ toReal (posMaxFinite fmt)
  · obtain ⟨hfinite, hvalue⟩ := hcontract.finite hrange
    rw [ite_eq_left hfinite, hvalue, clampAt_eq_self fmt hrange]
  · have hbeyond := not_le.mp hrange
    have hword : (if isFinite result then result else maxFinite fmt sign) =
        maxFinite fmt sign := by
      split_ifs with hfinite
      · have hresult := hcontract.overflow hbeyond
        simp only [directedOverflow, IEEERoundingMode.overflowRoundsMagnitudeUp, ite_true]
          at hresult
        rw [hresult, isFinite_nativeOverflow_eq, decide_eq_true_eq] at hfinite
        rw [hresult]
        simp [nativeOverflow, hfinite]
      · rfl
    have hy : y ≠ 0 := by
      rintro rfl
      rw [roundAt_zero, abs_zero] at hbeyond
      exact absurd (toReal_posMaxFinite_pos fmt) (not_lt.mpr hbeyond.le)
    rw [hword, toReal_maxFinite, clampAt_of_lt_abs hbeyond, hsign hy]
    by_cases hneg : y < 0
    · have hround : roundAt fmt y < 0 := by
        refine lt_of_le_of_ne (roundAt_nonpos fmt hneg.le) fun hzero => ?_
        rw [hzero, abs_zero] at hbeyond
        exact absurd (toReal_posMaxFinite_pos fmt) (not_lt.mpr hbeyond.le)
      simp [hneg, hround]
    · have hround : ¬roundAt fmt y < 0 :=
        not_lt.mpr (roundAt_nonneg fmt (not_lt.mp hneg))
      simp [hneg, hround]

/-- The sign bit of a finite word is set exactly when its value is negative, unless the value is
zero. -/
private theorem signBit_eq_decide_of_toReal_ne_zero {x : Model fmt} (hx : isFinite x = true)
    (hne : toReal x ≠ 0) : signBit x = decide (toReal x < 0) := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [signBit_eq_true_of_toReal_neg hneg, decide_eq_true hneg]
  · rw [signBit_eq_false_of_toReal_pos hx hpos, decide_eq_false (not_lt.mpr hpos.le)]

/--
**The value of a saturating conversion.** For a finite operand and every destination encoding,
the nearest-even saturating conversion is finite (`isFinite_saturatingCast`) and denotes the grid
rounding of the operand clipped to the finite range of the destination.
-/
theorem toReal_saturatingCast {x : Model src} (hx : isFinite x = true) :
    toReal (saturatingCast src dst x) = clampAt dst (roundAt dst (toReal x)) := by
  have hnan := isNaN_eq_false_of_isFinite_eq_true x hx
  have h := toReal_saturate_of_roundsTo (cast_roundsTo (dst := dst) hx)
    (signBit_eq_decide_of_toReal_ne_zero hx)
  simpa [saturatingCast, hnan] using h

/-- **Saturating conversion is monotone**: finite operands in one order convert to values in
that order. -/
theorem toReal_saturatingCast_mono {x y : Model src} (hx : isFinite x = true)
    (hy : isFinite y = true) (hxy : toReal x ≤ toReal y) :
    toReal (saturatingCast src dst x) ≤ toReal (saturatingCast src dst y) := by
  rw [toReal_saturatingCast hx, toReal_saturatingCast hy]
  exact max_le_max le_rfl (min_le_min (roundAt_mono dst hxy) le_rfl)

/-! ## The quantizer with the saturating policy -/

namespace Policy

/-- Packing a rounded normal significand with two overflow words: both results are their
overflow word, or the two results are equal. -/
private theorem packRoundedNormal_overflow_cases (fmt : FloatFormat) (sign : Bool)
    (overflow overflow' : Model fmt) (exponent : Int) (mantissa : Nat) :
    (packRoundedNormal fmt sign overflow exponent mantissa = overflow ∧
        packRoundedNormal fmt sign overflow' exponent mantissa = overflow') ∨
      packRoundedNormal fmt sign overflow exponent mantissa =
        packRoundedNormal fmt sign overflow' exponent mantissa := by
  unfold packRoundedNormal
  dsimp only
  split_ifs <;> first | exact .inl ⟨rfl, rfl⟩ | exact .inr rfl

/--
The overflow policy of the quantizer decides one thing. For every rounding rule and every
entropy, under gradual underflow: with two overflow policies either both results are their
overflow word, or the two results are the same word.
-/
theorem roundRatGeneralOfDenNeZero_overflow_cases (fmt : FloatFormat) (rounding : RoundingMode)
    (overflow overflow' : OverflowMode) (entropy : Nat) (sign : Bool) (num den : Nat)
    (hden : den ≠ 0) :
    (roundRatGeneralOfDenNeZero fmt { rounding, overflow } entropy sign num den hden =
          overflowResult fmt overflow rounding sign ∧
        roundRatGeneralOfDenNeZero fmt { rounding, overflow := overflow' } entropy sign num den
            hden = overflowResult fmt overflow' rounding sign) ∨
      roundRatGeneralOfDenNeZero fmt { rounding, overflow } entropy sign num den hden =
        roundRatGeneralOfDenNeZero fmt { rounding, overflow := overflow' } entropy sign num den
          hden := by
  unfold roundRatGeneralOfDenNeZero
  simp only [applyUnderflow]
  split_ifs <;> first
    | exact .inr rfl
    | exact .inl ⟨rfl, rfl⟩
    | exact packRoundedNormal_overflow_cases fmt sign _ _ _ _

/--
**The saturating quantizer.** Rounding an exact dyadic number with the policy
`QuantizationPolicy.saturating` gives its nearest-even rounding when that is finite, and
otherwise the largest finite value with the sign of the number.
-/
theorem roundDyadic_saturating (fmt : FloatFormat) (entropy : Nat) (d : Numerics.Dyadic) :
    roundDyadic fmt .saturating entropy d =
      if isFinite (Model.roundDyadic fmt d) then Model.roundDyadic fmt d
      else maxFinite fmt d.negative := by
  have hden : (RationalBinary.scaleByPowerOfTwo d.significand 1 d.exponent).2 ≠ 0 :=
    RationalBinary.scaleByPowerOfTwo_snd_ne_zero d.significand 1 d.exponent (by decide)
  have hsaturating : roundDyadic fmt .saturating entropy d =
      roundRatGeneralOfDenNeZero fmt { rounding := .nearest, overflow := .saturate } entropy
        d.negative (RationalBinary.scaleByPowerOfTwo d.significand 1 d.exponent).1
        (RationalBinary.scaleByPowerOfTwo d.significand 1 d.exponent).2 hden := by
    change roundDyadicGeneral fmt .saturating entropy d = _
    exact roundDyadicGeneral_eq_roundRatGeneralOfDenNeZero fmt .saturating entropy d
  have hnative : Model.roundDyadic fmt d =
      roundRatGeneralOfDenNeZero fmt { rounding := .nearest, overflow := .native } entropy
        d.negative (RationalBinary.scaleByPowerOfTwo d.significand 1 d.exponent).1
        (RationalBinary.scaleByPowerOfTwo d.significand 1 d.exponent).2 hden := by
    rw [← roundDyadicGeneral_eq_roundDyadic]
    exact (roundRatGeneralOfDenNeZero_nearest_dyadic_eq fmt d.negative entropy d.significand
      d.exponent).symm
  have hfinite := isFinite_roundRatGeneral_nearest fmt .saturate entropy d.negative
    (RationalBinary.scaleByPowerOfTwo d.significand 1 d.exponent).1
    (RationalBinary.scaleByPowerOfTwo d.significand 1 d.exponent).2 hden
    (by simp [overflowResult])
  rw [hsaturating, hnative]
  rcases roundRatGeneralOfDenNeZero_overflow_cases fmt .nearest .saturate .native entropy
      d.negative (RationalBinary.scaleByPowerOfTwo d.significand 1 d.exponent).1
      (RationalBinary.scaleByPowerOfTwo d.significand 1 d.exponent).2 hden with ⟨hs, hn⟩ | hsame
  · rw [hs, hn]
    simp only [overflowResult, overflowRoundsMagnitudeUp, directedOverflow, ite_true]
    split_ifs with hword
    · rw [isFinite_nativeOverflow_eq, decide_eq_true_eq] at hword
      simp [nativeOverflow, hword]
    · rfl
  · rw [← hsame, ite_eq_left hfinite]

end Policy

/--
**The executable saturating conversion computes `saturatingCast`.** For a finite operand, the
policy quantizer `Policy.castFinite?` with `QuantizationPolicy.saturating` returns the word
`saturatingCast src dst x`, whatever the entropy.
-/
theorem castFinite?_saturating (entropy : Nat) {x : Model src} (hx : isFinite x = true) :
    Policy.castFinite? src dst .saturating entropy x = some (saturatingCast src dst x) := by
  obtain ⟨d, hd⟩ := exists_toDyadic?_of_isFinite hx
  have hnan := isNaN_eq_false_of_isFinite_eq_true x hx
  simp only [Policy.castFinite?, hd, Option.map_some, Policy.roundDyadic_saturating,
    saturatingCast, hnan, cast_eq_roundDyadic hd, sign_eq_signBit_of_toDyadic?_some hd,
    Bool.false_eq_true, ite_false]

/-! ## A saturating operation through a wider format -/

/-- The sum of two finite words of an IEEE format is no NaN: it is finite or an infinity. -/
private theorem isNaN_roundDyadic (hfmt : fmt.isIEEE = true) (d : Numerics.Dyadic) :
    isNaN (roundDyadic fmt d) = false := by
  by_cases hrange : |roundAt fmt d.toReal| ≤ toReal (posMaxFinite fmt)
  · exact isNaN_eq_false_of_isFinite_eq_true _ ((roundDyadic_spec fmt d).1 hrange).1
  · rw [(roundDyadic_spec fmt d).2 (not_le.mp hrange),
      nativeOverflow_eq_signedInf_of_isIEEE fmt hfmt]
    split_ifs <;> simp

/-- The saturating conversion of a wide rounding of an exact value is the saturating rounding
of that value in the narrow format, when the plain conversion is the narrow rounding. -/
private theorem saturatingCast_roundDyadic (hwide : wide.isIEEE = true) (entropy : Nat)
    {exact exact' : Numerics.Dyadic} (hsign : exact'.negative = exact.negative)
    (hcast : cast wide narrow (roundDyadic wide exact') = roundDyadic narrow exact) :
    saturatingCast wide narrow (roundDyadic wide exact') =
      Policy.roundDyadic narrow .saturating entropy exact := by
  rw [Policy.roundDyadic_saturating, saturatingCast, isNaN_roundDyadic hwide, hcast,
    signBit_roundDyadic (FloatFormat.supportsSignedZero_eq_true_of_isIEEE wide hwide), hsign]
  simp

/--
**A saturating sum through a wider format.** Under the premises of `cast_add_cast`, the
saturating sum of two finite words of `narrow` (`addFinite?` with the saturating policy) is the
saturating conversion of their sum computed in `wide`: an 8-bit reduction step that adds in
binary16 and converts back with saturation is the saturating 8-bit sum.
-/
theorem addFinite?_saturating (hwide : wide.isIEEE = true) (hext : narrow.Extends wide)
    (hprec : 2 * narrow.fracWidth + 3 ≤ wide.fracWidth) (entropy : Nat) {a b : Model narrow}
    (ha : isFinite a = true) (hb : isFinite b = true) :
    addFinite? narrow .saturating entropy a b =
      some (saturatingCast wide narrow (add (cast narrow wide a) (cast narrow wide b))) := by
  obtain ⟨da, hda⟩ := exists_toDyadic?_of_isFinite ha
  obtain ⟨db, hdb⟩ := exists_toDyadic?_of_isFinite hb
  obtain ⟨da', hda'⟩ := exists_toDyadic?_of_isFinite
    (isFinite_cast_of_extends hext hwide .nearest ha)
  obtain ⟨db', hdb'⟩ := exists_toDyadic?_of_isFinite
    (isFinite_cast_of_extends hext hwide .nearest hb)
  obtain ⟨hra, hsa⟩ := toDyadic?_cast_of_extends hext hwide hda hda'
  obtain ⟨hrb, hsb⟩ := toDyadic?_cast_of_extends hext hwide hdb hdb'
  have hcast := cast_add_cast hwide hext hprec ha hb
  rw [add_eq_roundDyadic hda' hdb', add_eq_roundDyadic hda hdb] at hcast
  have hpolicy : Policy.addDyadic QuantizationPolicy.saturating.rounding da db =
      addDyadic da db := by
    by_cases hzero : (addDyadic da db).significand = 0
    · have hform : addDyadic da db = ⟨da.negative && db.negative, 0, 0⟩ :=
        Numerics.Dyadic.add_of_significand_eq_zero da db hzero
      simp [Policy.addDyadic, hform, Policy.zeroSumSign, QuantizationPolicy.saturating]
    · simp [Policy.addDyadic, hzero]
  rw [add_eq_roundDyadic hda' hdb',
    saturatingCast_roundDyadic hwide entropy (addDyadic_negative_congr hra hrb hsa hsb) hcast]
  simp [addFinite?, hda, hdb, hpolicy]

/--
**A saturating product through a wider format.** Under the premises of `cast_mul_cast`, the
saturating product of two finite words of `narrow` (`mulFinite?` with the saturating policy) is
the saturating conversion of their product computed in `wide`.
-/
theorem mulFinite?_saturating (hwide : wide.isIEEE = true) (hext : narrow.Extends wide)
    (hprec : 2 * narrow.fracWidth + 1 ≤ wide.fracWidth)
    (hmin : wide.minSubnormalExponent + 2 * ((narrow.fracWidth + 1 : ℕ) : ℤ) ≤
      narrow.minSubnormalExponent) (entropy : Nat) {a b : Model narrow}
    (ha : isFinite a = true) (hb : isFinite b = true) :
    mulFinite? narrow .saturating entropy a b =
      some (saturatingCast wide narrow (mul (cast narrow wide a) (cast narrow wide b))) := by
  obtain ⟨da, hda⟩ := exists_toDyadic?_of_isFinite ha
  obtain ⟨db, hdb⟩ := exists_toDyadic?_of_isFinite hb
  obtain ⟨da', hda'⟩ := exists_toDyadic?_of_isFinite
    (isFinite_cast_of_extends hext hwide .nearest ha)
  obtain ⟨db', hdb'⟩ := exists_toDyadic?_of_isFinite
    (isFinite_cast_of_extends hext hwide .nearest hb)
  obtain ⟨-, hsa⟩ := toDyadic?_cast_of_extends hext hwide hda hda'
  obtain ⟨-, hsb⟩ := toDyadic?_cast_of_extends hext hwide hdb hdb'
  have hcast := cast_mul_cast hwide hext hprec hmin ha hb
  rw [mul_eq_roundDyadic hda' hdb', mul_eq_roundDyadic hda hdb] at hcast
  have hsign : (mulDyadic da' db').negative = (mulDyadic da db).negative := by
    change (da'.negative ^^ db'.negative) = (da.negative ^^ db.negative)
    rw [hsa, hsb]
  rw [mul_eq_roundDyadic hda' hdb', saturatingCast_roundDyadic hwide entropy hsign hcast]
  simp [mulFinite?, mulFiniteSpec?, hda, hdb]

end Model
end FloatLib.Floats.Formats.BinaryInterchange
