/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLibHardware.Conversion
public import FloatLib.Floats.Formats.BinaryInterchange.Model.RealSemantics
public import FloatLib.Floats.Formats.BinaryInterchange.Operations.Classification.Runtime

import FloatLib.Floats.Formats.BinaryInterchange.Model.Fields.Optimized
import FloatLib.Floats.Formats.BinaryInterchange.Dyadic.Decode

/-!
# Both libraries read a word alike

For every word of an IEEE format, `toHardware` keeps the three fields, the class (zero, subnormal,
normal, infinite, quiet or signaling NaN), the sign and the exact value. So FloatLib's `toRat?` and
`toReal` are the rational decoding of lean-hardware-float.
-/

@[expose] public section

namespace FloatLib.HardwareFloat

open FloatLib.Floats.Formats.BinaryInterchange

variable {fmt : FloatFormat}

/-! ## Fields -/

/-- The all-ones exponent fields agree. -/
theorem maxBExp_hardwareFormat (fmt : FloatFormat) :
    (hardwareFormat fmt).maxBExp = fmt.expAllOnesNat := rfl

/-- The conventional biases agree. -/
theorem bias_hardwareFormat (fmt : FloatFormat) : (hardwareFormat fmt).bias = fmt.bias := rfl

/-- The stored fraction widths agree. -/
theorem fracBits_hardwareFormat (fmt : FloatFormat) :
    (hardwareFormat fmt).fracBits = fmt.fracWidth := rfl

/-- The sign bits agree. -/
@[simp] theorem sign_toHardware (x : Model fmt) : (toHardware x).sign = Model.signBit x := by
  rw [Model.signBit_eq_internal_apply]
  change (x.toNatBits / 2 ^ (fmt.expWidth + fmt.fracWidth) % 2 == 1) = _
  simp [Model.Internal.signBit, Nat.testBit_eq_decide_div_mod_eq, beq_eq_decide]

/-- The biased exponent fields agree. -/
@[simp] theorem bexp_toHardware (x : Model fmt) : (toHardware x).bexp = Model.expField x := by
  rw [Model.expField_eq_internal_apply]
  change x.toNatBits / 2 ^ fmt.fracWidth % 2 ^ fmt.expWidth = _
  simp [Model.Internal.expField, FloatFormat.expAllOnesNat, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]

/-- The fraction fields agree. -/
@[simp] theorem frac_toHardware (x : Model fmt) : (toHardware x).frac = Model.fracField x := by
  rw [Model.fracField_eq_internal_apply]
  change x.toNatBits % 2 ^ fmt.fracWidth = _
  simp [Model.Internal.fracField, FloatFormat.fracMaskNat, Nat.and_two_pow_sub_one_eq_mod]

/-- lean-hardware-float decodes a word by FloatLib's three fields. -/
theorem decode_toHardware (x : Model fmt) :
    IEEEFloat.decode (toHardware x) =
      if Model.expField x = fmt.expAllOnesNat then
        if Model.fracField x = 0 then .inf (Model.signBit x)
        else .nan (Model.signBit x) (Model.fracField x)
      else .finite (Model.signBit x) (Model.expField x) (Model.fracField x) := by
  simp only [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields, bexp_toHardware,
    frac_toHardware, sign_toHardware]
  rfl

/-! ## Classes -/

private theorem encoding_of_isIEEE (h : fmt.isIEEE = true) : fmt.encoding = .ieee :=
  FloatFormat.encoding_eq_ieee_of_isIEEE fmt h

private theorem expWidth_pos : 0 < (hardwareFormat fmt).e :=
  Nat.lt_of_lt_of_le Nat.zero_lt_two fmt.expWidth_ge_two

/-- A word is a NaN in both libraries or in neither. -/
theorem isNaN_toHardware (h : fmt.isIEEE = true) (x : Model fmt) :
    (toHardware x).isNaN = Model.isNaN x := by
  rw [Bool.eq_iff_iff, IEEEFloat.Bits.isNaN_iff, bexp_toHardware, frac_toHardware]
  simp [Model.isNaN, encoding_of_isIEEE h, Model.IEEE.isNaN, maxBExp_hardwareFormat]

/-- A word is an infinity in both libraries or in neither. -/
theorem isInf_toHardware (h : fmt.isIEEE = true) (x : Model fmt) :
    (toHardware x).isInf = Model.isInfinite x := by
  rw [Bool.eq_iff_iff, IEEEFloat.Bits.isInf_iff, bexp_toHardware, frac_toHardware]
  simp [Model.isInfinite, encoding_of_isIEEE h, Model.IEEE.isInfinite, maxBExp_hardwareFormat]

/-- A word is finite in both libraries or in neither. -/
theorem isFinite_toHardware (h : fmt.isIEEE = true) (x : Model fmt) :
    (toHardware x).isFinite = Model.isFinite x := by
  rw [Bool.eq_iff_iff, IEEEFloat.Bits.isFinite_iff, bexp_toHardware]
  simp [Model.isFinite, encoding_of_isIEEE h, Model.IEEE.isFinite, maxBExp_hardwareFormat]

/-- A word is a zero in both libraries or in neither. -/
theorem isZero_toHardware (h : fmt.isIEEE = true) (x : Model fmt) :
    (toHardware x).isZero = Model.isZero x := by
  rw [Bool.eq_iff_iff, IEEEFloat.Bits.isZero_iff _ expWidth_pos, bexp_toHardware, frac_toHardware]
  simp [Model.isZero, encoding_of_isIEEE h, Model.IEEE.isZero]

/-- A word is subnormal in both libraries or in neither. -/
theorem isSubnormal_toHardware (x : Model fmt) :
    (toHardware x).isSubnormal = Model.isSubnormal x := by
  rw [Bool.eq_iff_iff, IEEEFloat.Bits.isSubnormal_iff _ expWidth_pos, bexp_toHardware,
    frac_toHardware]
  simp [Model.isSubnormal]

/-- A word is normal in both libraries or in neither. -/
theorem isNormal_toHardware (h : fmt.isIEEE = true) (x : Model fmt) :
    (toHardware x).cls = .normal ↔ Model.isNormal x = true := by
  rw [IEEEFloat.Bits.isNormal_iff, bexp_toHardware]
  simp [Model.isNormal, Model.isFinite, encoding_of_isIEEE h, Model.IEEE.isFinite, and_comm,
    maxBExp_hardwareFormat]

/-! ## Values -/

/-- The exact rational value of a word, absent for infinities and NaNs, is the same. -/
theorem toRat?_toHardware (h : fmt.isIEEE = true) (x : Model fmt) :
    (toHardware x).toRat? = Model.toRat? x := by
  unfold IEEEFloat.Bits.toRat?
  rw [decode_toHardware]
  simp only [Model.toRat?, Model.toDyadic?, h, ite_true, Model.ieeeToDyadic?,
    Model.IEEE.isNaN, Model.IEEE.isInfinite]
  by_cases he : Model.expField x = fmt.expAllOnesNat
  · by_cases hf : Model.fracField x = 0 <;> simp [he, hf, IEEEFloat.Value.toRat?]
  · by_cases h0 : Model.expField x = 0
    · have hones : 0 ≠ fmt.expAllOnesNat := fmt.expAllOnesNat_pos.ne
      by_cases hf : Model.fracField x = 0
      · simp [hones, h0, hf, IEEEFloat.Value.toRat?, IEEEFloat.Value.sig]
      · cases hs : Model.signBit x <;>
          simp [hones, h0, hf, IEEEFloat.Value.toRat?, IEEEFloat.Value.sig, IEEEFloat.Value.qexp,
            IEEEFloat.Value.signRat, Numerics.Dyadic.toRat, Numerics.Dyadic.signedSignificand,
            FloatFormat.ieeeMinSubnormalExponent, bias_hardwareFormat, fracBits_hardwareFormat]
    · have hmax : max (Model.expField x) 1 = Model.expField x := by omega
      cases hs : Model.signBit x <;>
        simp [he, h0, IEEEFloat.Value.toRat?, IEEEFloat.Value.sig, IEEEFloat.Value.qexp,
          IEEEFloat.Value.signRat, Numerics.Dyadic.toRat, Numerics.Dyadic.signedSignificand,
          FloatFormat.ieeeNormalMantissaExpOffset, bias_hardwareFormat, fracBits_hardwareFormat,
          hmax, Model.pow2_eq_two_pow, sub_sub]

/-- FloatLib's real value is the rational decoding of lean-hardware-float, read as a real. -/
theorem toReal_eq_toHardware (h : fmt.isIEEE = true) (x : Model fmt) :
    Model.toReal x = (((toHardware x).toRat?.getD 0 : ℚ) : ℝ) := by
  rw [toRat?_toHardware h, Model.toReal_eq, Model.toRat?]
  cases Model.toDyadic? x <;> simp

end FloatLib.HardwareFloat
