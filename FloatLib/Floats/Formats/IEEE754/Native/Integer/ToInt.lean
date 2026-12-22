/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.DType.Semantics
public import FloatLib.Floats.Formats.IEEE754.Native.Integer.Rounding
public import FloatLib.Floats.Formats.IEEE754.Native.Representation -- shake: keep (public reexport)

import all Init.Data.SInt.Float
import all Init.Data.SInt.Float32
import FloatLib.Floats.Formats.IEEE754.Native.Integer.Widths

/-!
# Native floating point to signed integers

Lean's signed native casts, defined through its logical floating-point models, truncate toward
zero, saturate on overflow and infinities, and send NaN to zero. FloatLib's checked conversion
reports those exceptional cases as errors.

The shared policy below uses the same exact decoder and integral rounder as the checked
conversion. In range means the *truncated integer* is in range, so `127.75` converts to the
signed eight-bit integer `127` without complaint.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model

open FloatLib.Numerics
open Float.Model.UnpackedFloat

/--
Lean's integer conversion truncates FloatLib's exact finite value toward zero. Infinities map to
the caller's `lower` and `upper` endpoints, and NaN maps to zero.
-/
theorem toInt_toModel_eq {fmt : FloatFormat} (hfmt : fmt.isIEEE = true)
    (x : Model fmt) (lower upper : Int) :
    (toModel x).toInt lower upper =
      match exactValue x with
      | .finite d => roundDyadicToInt .towardZero d
      | .infinity negative => if negative then lower else upper
      | .nan _ _ _ => 0 := by
  have hencoding := FloatFormat.encoding_eq_ieee_of_isIEEE fmt hfmt
  simp only [exactValue, toDyadic?, hfmt, ↓reduceIte,
    ieeeToDyadic?_eq_unpackedToDyadic?_toModel, toModel, unpack]
  split <;> rename_i hExponentOnes
  · have hexp : expField x = fmt.expAllOnesNat := by
      rw [← unpackExponent_toNat x, hExponentOnes]
      exact toNat_neg_one_exponentBits fmt
    split <;> rename_i hMantissa
    · have hfrac : fracField x = 0 := by
        rw [← unpackMantissa_toNat x, hMantissa]
        rfl
      simp only [unpackedToDyadic?, isInfinite, hencoding, IEEE.isInfinite, hexp, hfrac,
        beq_self_eq_true, Bool.and_self, ↓reduceIte]
      rw [← modelSignBit_ofBitVec_unpackSign x]
      cases Sign.ofBitVec (unpackSign (toModelBits x)) <;> rfl
    · have hfrac : fracField x ≠ 0 := by
        intro h
        apply hMantissa
        apply BitVec.toNat_inj.mp
        rw [unpackMantissa_toNat x, h]
        rfl
      simp [unpackedToDyadic?, isInfinite, hencoding, IEEE.isInfinite, hexp, hfrac, toInt]
  · split
    · split
      · simp [unpackedToDyadic?, toInt, roundDyadicToInt]
      · exact roundToInt_eq_roundDyadicToInt _ _ _
    · exact roundToInt_eq_roundDyadicToInt _ _ _

end FloatLib.Floats.Formats.BinaryInterchange.Model

namespace FloatLib.Numerics.Representations.FixedInt

private theorem ofIntSaturating_eq_ite {width : Nat} (n : Int) :
    ofIntSaturating (width := width) n =
      if minValue width ≤ n then
        if n ≤ maxValue width then ofInt n else maxCode width
      else minCode width := by
  have hbounds := minValue_le_maxValue (width := width)
  split <;> rename_i hlower
  · split <;> rename_i hupper
    · simp [ofIntSaturating, clamp_eq_self (show InRange width n from ⟨hlower, hupper⟩)]
    · rw [ofIntSaturating, clamp, Quantization.Saturating.clamp,
        min_eq_left (by omega), max_eq_right hbounds]
      exact ofInt_toInt (maxCode width)
  · rw [ofIntSaturating, clamp, Quantization.Saturating.clamp,
      min_eq_right (by omega), max_eq_left (by omega)]
    exact ofInt_toInt (minCode width)

end FloatLib.Numerics.Representations.FixedInt

namespace FloatLib.Floats.Formats.BinaryInterchange.ExecDType

open FloatLib.Numerics
open FloatLib.Numerics.Representations

/--
Toward-zero signed conversion with Lean's native exceptional-value policy.

It uses the checked conversion's exact decoder and integral rounder, then saturates finite
overflow. A nonzero finite source whose exponent exceeds `width` gives the endpoint of its sign
before its integer is formed, which is the saturation of that integer
(`convertToIntegerExactSaturating_of_exactValue_eq_finite`). Infinities select their signed
endpoint and NaN selects zero.
-/
def convertToIntegerExactSaturating {fmt : FloatFormat} (width : Nat) (x : Model fmt)
    : FixedInt width :=
  match Model.exactValue x with
  | .finite d =>
      if d.significand ≠ 0 ∧ (width : Int) < d.exponent then
        if d.negative then FixedInt.minCode width else FixedInt.maxCode width
      else FixedInt.ofIntSaturating (Model.roundDyadicToInt .towardZero d)
  | .infinity negative => if negative then FixedInt.minCode width else FixedInt.maxCode width
  | .nan _ _ _ => FixedInt.ofInt 0

/--
A finite source converts to the saturating encoding of its integer truncated toward zero, for
every width and format descriptor. A nonzero source whose exponent exceeds `width` lies beyond the
signed range on the side of its sign (`roundDyadicToInt_beyond_of_lt_exponent`), so that encoding
is the endpoint of its sign.
-/
theorem convertToIntegerExactSaturating_of_exactValue_eq_finite {fmt : FloatFormat}
    {width : Nat} (x : Model fmt) (d : Numerics.Dyadic) (hvalue : Model.exactValue x = .finite d) :
    convertToIntegerExactSaturating width x =
      FixedInt.ofIntSaturating (Model.roundDyadicToInt .towardZero d) := by
  simp only [convertToIntegerExactSaturating, hvalue]
  split
  · rename_i hlarge
    have hbeyond := roundDyadicToInt_beyond_of_lt_exponent (width := width) .towardZero
      hlarge.1 hlarge.2
    have hbounds := FixedInt.minValue_le_maxValue (width := width)
    rw [FixedInt.ofIntSaturating_eq_ite]
    cases hnegative : d.negative <;> rw [hnegative] at hbeyond
    · rw [ite_eq_right Bool.false_ne_true] at hbeyond ⊢
      rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_left rfl] at hbeyond ⊢
      rw [ite_eq_right (by omega)]
  · rfl

/--
The native policy is the saturating integer encoder applied to Lean's model result. At width zero
both sides are the unique empty word.
-/
theorem convertToIntegerExactSaturating_eq_ofIntSaturating_toModel
    {fmt : FloatFormat} {width : Nat} (hfmt : fmt.isIEEE = true)
    (x : Model fmt) :
    convertToIntegerExactSaturating width x =
      FixedInt.ofIntSaturating
        ((Model.toModel x).toInt (FixedInt.minValue width) (FixedInt.maxValue width)) := by
  rcases Nat.eq_zero_or_pos width with rfl | hwidth
  · cases convertToIntegerExactSaturating 0 x
    cases FixedInt.ofIntSaturating (width := 0)
      ((Model.toModel x).toInt (FixedInt.minValue 0) (FixedInt.maxValue 0))
    congr 1
    exact Subsingleton.elim _ _
  rw [Model.toInt_toModel_eq hfmt]
  have hbounds := FixedInt.minValue_le_maxValue (width := width)
  have hlower : FixedInt.InRange width (FixedInt.minValue width) := ⟨le_rfl, hbounds⟩
  have hupper : FixedInt.InRange width (FixedInt.maxValue width) := ⟨hbounds, le_rfl⟩
  have hzero : FixedInt.InRange width 0 := by
    unfold FixedInt.InRange
    rw [FixedInt.minValue_eq hwidth, FixedInt.maxValue_eq]
    have hp : (0 : Int) < 2 ^ (width - 1) := Int.pow_pos (by decide)
    omega
  cases hv : Model.exactValue x with
  | finite d => rw [convertToIntegerExactSaturating_of_exactValue_eq_finite x d hv]
  | infinity negative =>
      cases negative <;>
        simp only [convertToIntegerExactSaturating, hv, Bool.false_eq_true, ↓reduceIte,
          FixedInt.ofIntSaturating, FixedInt.clamp_eq_self hlower,
          FixedInt.clamp_eq_self hupper]
      · exact (FixedInt.ofInt_toInt (FixedInt.maxCode width)).symm
      · exact (FixedInt.ofInt_toInt (FixedInt.minCode width)).symm
  | nan negative signaling payload =>
      simp [convertToIntegerExactSaturating, hv, FixedInt.ofIntSaturating,
        FixedInt.clamp_eq_self hzero]

/-- For an IEEE descriptor, saturating conversion clamps the bounded integer returned by
the unpacked model. The width may be zero. -/
private theorem convertToIntegerExactSaturating_eq_of_unpack {fmt : FloatFormat} {width : Nat}
    {x : Model fmt} {unpacked : Float.Model.UnpackedFloat} (hfmt : fmt.isIEEE = true)
    (hunpack : Model.toModel x = unpacked) :
    convertToIntegerExactSaturating width x = FixedInt.ofIntSaturating
      (unpacked.toInt (FixedInt.minValue width) (FixedInt.maxValue width)) := by
  rw [convertToIntegerExactSaturating_eq_ofIntSaturating_toModel hfmt, hunpack]

/-- Checked conversion agrees with native saturation whenever its rounded integer is in range. -/
theorem convertToIntegerExactSaturating_of_exactValue_eq_finite_of_inRange
    {fmt : FloatFormat} {width : Nat} (x : Model fmt) (d : Numerics.Dyadic)
    (hvalue : Model.exactValue x = .finite d)
    (hrange : FixedInt.InRange width (Model.roundDyadicToInt .towardZero d)) :
    convertToIntegerExact (width := width) x .towardZero =
      .success (convertToIntegerExactSaturating width x)
        { inexact := !Model.dyadicIsIntegral d } := by
  rw [convertToIntegerExact_of_exactValue_eq_finite_of_inRange x .towardZero d hvalue hrange,
    convertToIntegerExactSaturating_of_exactValue_eq_finite x d hvalue]
  simp [FixedInt.ofIntSaturating, FixedInt.clamp_eq_self hrange]

/-- On an in-range truncated integer, native saturation and the checked API return the same code. -/
theorem convertToIntegerExactSaturating_of_exactValue_eq_finite_of_real_inRange
    {fmt : FloatFormat} {width : Nat} (x : Model fmt) (d : Numerics.Dyadic)
    (hvalue : Model.exactValue x = .finite d)
    (hrange : FixedInt.InRange width
      (if 0 ≤ d.toReal then ⌊d.toReal⌋ else ⌈d.toReal⌉)) :
    convertToIntegerExact (width := width) x .towardZero =
      .success (convertToIntegerExactSaturating width x)
        { inexact := !Model.dyadicIsIntegral d } := by
  rw [convertToIntegerExact_towardZero_of_exactValue_eq_finite_of_inRange x d hvalue hrange]
  rw [← Model.roundDyadicToInt_towardZero] at hrange ⊢
  rw [convertToIntegerExactSaturating_of_exactValue_eq_finite x d hvalue]
  simp [FixedInt.ofIntSaturating, FixedInt.clamp_eq_self hrange]

/-- Out-of-range finite values saturate natively but are rejected by the checked conversion. -/
theorem convertToIntegerExactSaturating_of_exactValue_eq_finite_of_not_inRange
    {fmt : FloatFormat} {width : Nat} (x : Model fmt) (d : Numerics.Dyadic)
    (hvalue : Model.exactValue x = .finite d)
    (hrange : ¬FixedInt.InRange width (Model.roundDyadicToInt .towardZero d)) :
    convertToIntegerExactSaturating width x =
        FixedInt.ofIntSaturating (Model.roundDyadicToInt .towardZero d) ∧
      convertToIntegerExact (width := width) x .towardZero = .failure .outOfRange := by
  exact ⟨convertToIntegerExactSaturating_of_exactValue_eq_finite x d hvalue,
    convertToIntegerExact_of_exactValue_eq_finite_of_not_inRange x .towardZero d hvalue hrange⟩

/-- Infinity saturates to its signed endpoint while the checked API reports signed infinity. -/
theorem convertToIntegerExactSaturating_of_exactValue_eq_infinity
    {fmt : FloatFormat} (width : Nat) (x : Model fmt) (negative : Bool)
    (hvalue : Model.exactValue x = .infinity negative) :
    convertToIntegerExactSaturating width x =
        (if negative then FixedInt.minCode width else FixedInt.maxCode width) ∧
      convertToIntegerExact (width := width) x .towardZero =
        .failure (.infinity .source negative) := by
  exact ⟨by simp [convertToIntegerExactSaturating, hvalue],
    convertToIntegerExact_of_exactValue_eq_infinity x .towardZero negative hvalue⟩

/--
NaN maps to zero natively. The checked failure keeps its sign, signaling class, and diagnostic
payload without the quiet bit.
-/
theorem convertToIntegerExactSaturating_of_exactValue_eq_nan
    {fmt : FloatFormat} (width : Nat) (x : Model fmt) (negative signaling : Bool) (payload : Nat)
    (hvalue : Model.exactValue x = .nan negative signaling payload) :
    convertToIntegerExactSaturating width x = FixedInt.ofInt 0 ∧
      convertToIntegerExact (width := width) x .towardZero =
        .failure (.exceptional .source
          (.nan (some (Model.payloadOfNaNField signaling payload fmt.encoding)) negative
            signaling)) := by
  exact ⟨by simp [convertToIntegerExactSaturating, hvalue],
    convertToIntegerExact_of_exactValue_eq_nan x .towardZero negative signaling payload hvalue⟩

end FloatLib.Floats.Formats.BinaryInterchange.ExecDType

namespace FloatLib.Numerics.Representations.FixedInt

private theorem encode_clamp_eq {α : Type*} {width : Nat} (encode : α → FixedInt width)
    (low high middle : α) (n : Int) (hlow : encode low = minCode width)
    (hhigh : encode high = maxCode width) (hmiddle : encode middle = ofInt n) :
    encode (if minValue width ≤ n then if n ≤ maxValue width then middle else high else low) =
      ofIntSaturating n := by
  rw [ofIntSaturating_eq_ite]
  split <;> first | assumption | split <;> assumption

private theorem iSize_ofIntClamp (n : Int) :
    (⟨(ISize.ofIntClamp n).toBitVec⟩ : FixedInt System.Platform.numBits) =
      ofIntSaturating n := by
  rw [ofIntSaturating_eq_ite]
  unfold ISize.ofIntClamp
  simp only [minValue_eq (width := System.Platform.numBits)
      (by cases System.Platform.numBits_eq <;> omega), maxValue_eq,
    ISize.toInt_minValue, ISize.toInt_maxValue]
  split_ifs <;> simp only [ISize.toBitVec_ofIntLE, ISize.toBitVec_minValue,
    ISize.toBitVec_maxValue] <;> rfl

/--
Lean's platform-size clamp at the `ISize` bounds is FloatLib saturation at the matching `FixedInt`
bounds, for any conversion `f` that takes its bounds as arguments.
-/
private theorem iSize_ofIntClamp_bounds (f : Int → Int → Int) :
    (⟨(ISize.ofIntClamp (f ISize.minValue.toInt ISize.maxValue.toInt)).toBitVec⟩ :
        FixedInt System.Platform.numBits) =
      ofIntSaturating
        (f (minValue System.Platform.numBits) (maxValue System.Platform.numBits)) := by
  rw [minValue_eq (by cases System.Platform.numBits_eq <;> omega),
    maxValue_eq, ← ISize.toInt_minValue, ← ISize.toInt_maxValue]
  exact iSize_ofIntClamp _

end FloatLib.Numerics.Representations.FixedInt

namespace FloatLib.Floats.ExecFloat.Binary

open Formats.BinaryInterchange
open Numerics.Representations

set_option linter.style.whitespace false in -- it misreads `s!` strings and quotations here
local macro "native_to_signed" : command =>
  nativeSignedRules (fromInt := false) fun integer width native binary name => do
    let x := Lean.mkIdent `x
    let cast := Lean.mkIdent (native.getId ++ .mkSimple s!"to{integer.getId}")
    let importValue := Lean.mkIdent (.mkSimple s!"of{native.getId}")
    let unpack := Lean.mkIdent (`Model ++ .mkSimple s!"toModel_of{native.getId}Model")
    let clamp ← if integer.getId == `ISize then
        `(FixedInt.iSize_ofIntClamp_bounds ($x).toModel.unpack.toInt)
      else do
        let low := Lean.mkIdent (integer.getId ++ `minValue)
        let high := Lean.mkIdent (integer.getId ++ `maxValue)
        let ofInt := Lean.mkIdent (integer.getId ++ `ofInt)
        `(FixedInt.encode_clamp_eq (fun value : $integer => ⟨value.toBitVec⟩)
          $low $high ($ofInt _) _ rfl rfl rfl)
    let policy := match integer.getId with
      | `ISize => "saturates to the platform's signed interval."
      | `Int8 => "uses the shared toward-zero, saturation, and NaN-to-zero policy."
      | _ => "uses the shared signed conversion policy."
    let doc := generatedDoc s!"Native {binary.getId.toString.toLower} to `{integer.getId}` {policy}"
    `($doc:docComment theorem $name ($x : $native) :
        (⟨($cast $x).toBitVec⟩ : FixedInt $width) =
          ExecDType.convertToIntegerExactSaturating $width (toModel ($importValue $x : $binary)) :=
      ($clamp).trans (ExecDType.convertToIntegerExactSaturating_eq_of_unpack (by decide)
        ($unpack ($x).toModel)).symm)

native_to_signed

end FloatLib.Floats.ExecFloat.Binary
