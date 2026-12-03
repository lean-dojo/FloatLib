/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.LeanModel.MulDiv
public import FloatLib.Floats.Formats.BinaryInterchange.Configured
public import FloatLib.Floats.Formats.IEEE754.Native.AddSub
public import FloatLib.Floats.Formats.IEEE754.Native.Compare
public import FloatLib.Floats.Formats.IEEE754.Native.Integer.Constructors
public import FloatLib.Floats.Formats.IEEE754.Native.Integer.FromInt
public import FloatLib.Floats.Formats.IEEE754.Native.Integer.ToInt
public import FloatLib.Floats.Formats.IEEE754.Native.MulDiv
public import FloatLib.Floats.Formats.IEEE754.Native.Representation
public import FloatLib.Floats.Formats.IEEE754.Native.Sqrt

/-!
# Native logical-model bridges

These regressions apply the public FloatLib bridges to symbolic inputs and selected boundary
cases. Concrete results are kernel-checked, and no host floating-point operation runs. The file
imports `Configured`, as client code does, so its operations elaborate with the first-order
binary32 and binary64 instances.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.NativeModel

open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.ExecFloat.Binary.Conversion
open FloatLib.Numerics
open FloatLib.Numerics.Representations

/-- Every native binary32 value survives the public import/export roundtrip. -/
theorem native32_roundtrip (value : Float32) :
    ExecFloat.Binary.toFloat32 (ExecFloat.Binary.ofFloat32 value : Binary32) = value :=
  ExecFloat.Binary.toFloat32_ofFloat32 value

/-- Every native binary64 value survives the public import/export roundtrip. -/
theorem native64_roundtrip (value : Float) :
    ExecFloat.Binary.toFloat (ExecFloat.Binary.ofFloat value : Binary64) = value :=
  ExecFloat.Binary.toFloat_ofFloat value

/-- A negative signaling NaN loses its sign and payload at the native boundary. -/
theorem native32_nan_canonicalized :
    ExecFloat.Binary.toBits32
      (ExecFloat.Binary.ofFloat32
        (ExecFloat.Binary.toFloat32 (ExecFloat.Binary.ofBits32 0xff800001))) = 0x7fc00000 := by
  rw [ExecFloat.Binary.ofFloat32_toFloat32]
  decide +kernel

/-- The integer constructor satisfies the conversion contract for any IEEE descriptor. -/
theorem integer_conversion_spec (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (n : Int) :
    specWith id Context.default (.finite (SignedRat.ofRat (n : Rat)))
      (.success (Model.ofModel fmt (Float.Model.UnpackedFloat.ofInt fmt.toModel n))
        (finiteStatus Context.default (n : Rat)
          (Model.ofModel fmt (Float.Model.UnpackedFloat.ofInt fmt.toModel n)))) :=
  Model.ofInt_conversion_spec fmt hfmt id n

/-- At the first binary32 integer tie, the even endpoint is the lower integer. -/
theorem int64_to_native32_tie_down :
    (ExecFloat.Binary.toModel
      (ExecFloat.Binary.ofFloat32 (16777217 : Int64).toFloat32 : Binary32)).toNatBits =
      0x4b800000 := by
  rw [ExecFloat.Binary.toModel_ofFloat32_int64ToFloat32]
  decide +kernel

/-- At the next tie, the even endpoint is the upper integer. -/
theorem int64_to_native32_tie_up :
    (ExecFloat.Binary.toModel
      (ExecFloat.Binary.ofFloat32 (16777219 : Int64).toFloat32 : Binary32)).toNatBits =
      0x4b800002 := by
  rw [ExecFloat.Binary.toModel_ofFloat32_int64ToFloat32]
  decide +kernel

/-- Natural construction beyond `UInt64` still rounds a binary32 tie to the even endpoint. -/
theorem nat_to_native32_large_tie :
    (ExecFloat.Binary.toModel
      (ExecFloat.Binary.ofFloat32 (Float32.ofNat (2 ^ 80 + 2 ^ 56)) : Binary32)).toNatBits =
      0x67800000 := by
  rw [ExecFloat.Binary.toModel_ofFloat32_ofNat]
  decide +kernel

/-- An unbounded negative integer rounds directly to binary64 without narrowing its magnitude. -/
theorem int_to_native64_large_negative_tie :
    (ExecFloat.Binary.toModel
      (ExecFloat.Binary.ofFloat ((-(2 ^ 80 + 2 ^ 27) : Int).toFloat) : Binary64)).toNatBits =
      0xc4f0000000000000 := by
  rw [ExecFloat.Binary.toModel_ofFloat_convertFromInt]
  decide +kernel

/-- Range checking applies after truncation: 127.75 still converts to signed eight-bit 127. -/
theorem native64_int8_boundary_fraction :
    (⟨(Float.ofBits 0x405ff00000000000).toInt8.toBitVec⟩ : FixedInt 8).toInt = 127 := by
  rw [ExecFloat.Binary.convertToIntegerExact8_eq_convertToIntegerExactSaturating]
  decide +kernel

/-- Finite overflow saturates at the positive signed endpoint. -/
theorem native64_int8_saturates :
    (⟨(Float.ofBits 0x4060000000000000).toInt8.toBitVec⟩ : FixedInt 8).toInt = 127 := by
  rw [ExecFloat.Binary.convertToIntegerExact8_eq_convertToIntegerExactSaturating]
  decide +kernel

/-- Negative infinity selects the negative signed endpoint. -/
theorem native32_int8_negative_infinity :
    (⟨(-Float32.inf).toInt8.toBitVec⟩ : FixedInt 8).toInt = -128 := by
  rw [ExecFloat.Binary.float32ToInt8_eq_convertToIntegerExactSaturating]
  decide +kernel

/-- The native integer policy maps NaN to zero. -/
theorem native32_int8_nan :
    (⟨Float32.nan.toInt8.toBitVec⟩ : FixedInt 8).toInt = 0 := by
  rw [ExecFloat.Binary.float32ToInt8_eq_convertToIntegerExactSaturating]
  decide +kernel

/-- Checked integer conversion retains a negative signaling NaN's sign, class, and payload. -/
theorem checked32_int8_nan_metadata :
    ExecDType.convertToIntegerExact (width := 8)
      (Model.ofNatBits 0xff800005 : Model FloatFormat.binary32) .towardZero =
        .failure (.exceptional .source (.nan (some 5) true true)) := by
  decide +kernel

/-- Checked integer failures retain a quiet NaN's diagnostic payload without its quiet bit. -/
theorem checked32_int8_quiet_nan_metadata :
    ExecDType.convertToIntegerExact (width := 8)
      (Model.ofNatBits 0xffc00005 : Model FloatFormat.binary32) .towardZero =
        .failure (.exceptional .source (.nan (some 5) true false)) := by
  decide +kernel

/-- Import commutes with both public binary64 operations on arbitrary finite native operands. -/
theorem native64_add_sub_commute (x y : Float)
    (hx : x.isFinite = true) (hy : y.isFinite = true) :
    (ExecFloat.Binary.ofFloat (x + y) : Binary64) =
        ExecFloat.Binary.ofFloat x + ExecFloat.Binary.ofFloat y ∧
      (ExecFloat.Binary.ofFloat (x - y) : Binary64) =
        ExecFloat.Binary.ofFloat x - ExecFloat.Binary.ofFloat y :=
  ⟨ExecFloat.Binary.ofFloat_add_of_isFinite x y hx hy,
    ExecFloat.Binary.ofFloat_sub_of_isFinite x y hx hy⟩

/-- The finite-input addition bridge permits overflow to infinity. -/
theorem native32_add_overflow :
    ExecFloat.Binary.toBits32
      (ExecFloat.Binary.ofFloat32 (Float32.ofBits 0x7f7fffff) +
        ExecFloat.Binary.ofFloat32 (Float32.ofBits 0x7f7fffff)) = 0x7f800000 := by
  rw [← ExecFloat.Binary.ofFloat32_add_of_isFinite _ _ (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Import commutes with binary64 multiplication and division on arbitrary finite operands. -/
theorem native64_mul_div_commute (x y : Float)
    (hx : x.isFinite = true) (hy : y.isFinite = true) :
    (ExecFloat.Binary.ofFloat (x * y) : Binary64) =
        ExecFloat.Binary.ofFloat x * ExecFloat.Binary.ofFloat y ∧
      (ExecFloat.Binary.ofFloat (x / y) : Binary64) =
        ExecFloat.Binary.ofFloat x / ExecFloat.Binary.ofFloat y :=
  ⟨ExecFloat.Binary.ofFloat_mul_of_isFinite x y hx hy,
    ExecFloat.Binary.ofFloat_div_of_isFinite x y hx hy⟩

/-- The finite-input multiplication bridge permits overflow to infinity. -/
theorem native32_mul_overflow :
    ExecFloat.Binary.toBits32
      (ExecFloat.Binary.ofFloat32 (Float32.ofBits 0x7f7fffff) *
        ExecFloat.Binary.ofFloat32 (Float32.ofBits 0x40000000)) = 0x7f800000 := by
  rw [← ExecFloat.Binary.ofFloat32_mul_of_isFinite _ _ (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- The finite-input division bridge covers division by a signed zero: `1 / -0` is `-∞`. -/
theorem native32_div_negZero :
    ExecFloat.Binary.toBits32
      (ExecFloat.Binary.ofFloat32 (Float32.ofBits 0x3f800000) /
        ExecFloat.Binary.ofFloat32 (Float32.ofBits 0x80000000)) = 0xff800000 := by
  rw [← ExecFloat.Binary.ofFloat32_div_of_isFinite _ _ (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- The finite-input division bridge covers `0 / 0`, Lean's canonical quiet NaN. -/
theorem native32_div_zero_zero :
    ExecFloat.Binary.toBits32
      (ExecFloat.Binary.ofFloat32 (Float32.ofBits 0) /
        ExecFloat.Binary.ofFloat32 (Float32.ofBits 0)) = 0x7fc00000 := by
  rw [← ExecFloat.Binary.ofFloat32_div_of_isFinite _ _ (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- A zero provisional quotient still rounds: the least binary64 subnormal over 1.5 is itself. -/
theorem unpacked64_div_zero_quotient :
    Model.roundAt FloatFormat.binary64
        (Model.toReal (Model.ofNatBits (fmt := .binary64) 1) /
          Model.toReal (Model.ofNatBits (fmt := .binary64) 0x3ff8000000000000)) =
      Model.toReal (Model.ofNatBits (fmt := .binary64) 1) := by
  rw [← Model.toReal_ofModel_div_toModel_eq_roundAt (by decide) _ _
    (by decide +kernel) (by decide +kernel)]
  exact congrArg Model.toReal (by decide +kernel)

/-- The quotient's sign reaches the result: the negative least subnormal over 1.5 is itself. -/
theorem unpacked64_div_zero_quotient_negative :
    Model.roundAt FloatFormat.binary64
        (Model.toReal (Model.ofNatBits (fmt := .binary64) 0x8000000000000001) /
          Model.toReal (Model.ofNatBits (fmt := .binary64) 0x3ff8000000000000)) =
      Model.toReal (Model.ofNatBits (fmt := .binary64) 0x8000000000000001) := by
  rw [← Model.toReal_ofModel_div_toModel_eq_roundAt (by decide) _ _
    (by decide +kernel) (by decide +kernel)]
  exact congrArg Model.toReal (by decide +kernel)

example : (Float.Model.UnpackedFloat.divCore Float.Model.Format.binary64
    1 (-1074) (3 * 2 ^ 51) (-52)).1 = 0 := by decide +kernel

/-- A subnormal product at a tie rounds to the even neighbor without an exponent premise. -/
theorem unpacked64_mul_subnormal_tie :
    Model.roundAt FloatFormat.binary64
        (Model.toReal (Model.ofNatBits (fmt := .binary64) 1) *
          Model.toReal (Model.ofNatBits (fmt := .binary64) 0x3ff8000000000000)) =
      Model.toReal (Model.ofNatBits (fmt := .binary64) 2) := by
  rw [← Model.toReal_ofModel_mul_toModel_eq_roundAt (by decide) _ _ (by decide +kernel)]
  exact congrArg Model.toReal (by decide +kernel)

-- Arbitrary unpacked operands still need the exponent premise: this exact product is 1, but
-- Lean's result packs to the least subnormal.
example : Float.Model.UnpackedFloat.pack Float.Model.Format.binary64
    (Float.Model.UnpackedFloat.mul Float.Model.Format.binary64
      (.finite .positive 1 0 (by decide)) (.finite .positive 1 0 (by decide))) = 1#64 := by
  decide +kernel

/-- Public configured binary32 square root commutes with native export on every input word. -/
theorem native32_sqrt_commutes (value : ExecFloat.Binary 8 23) :
    ExecFloat.Binary.toFloat32 (ExecFloat.sqrt value) =
      (ExecFloat.Binary.toFloat32 value).sqrt :=
  ExecFloat.Binary.toFloat32_sqrt value

/-- Public configured binary64 square root commutes with native export on every input word. -/
theorem native64_sqrt_commutes (value : ExecFloat.Binary 11 52) :
    ExecFloat.Binary.toFloat (ExecFloat.sqrt value) =
      (ExecFloat.Binary.toFloat value).sqrt :=
  ExecFloat.Binary.toFloat_sqrt value

/-- Square root preserves negative zero through the configured operation and native adapter. -/
theorem native64_sqrt_negative_zero :
    (ExecFloat.Binary.toFloat
      (ExecFloat.sqrt (ExecFloat.Binary.ofBits64 0x8000000000000000))).toBits =
      0x8000000000000000 := by
  rw [ExecFloat.Binary.toFloat_sqrt]
  decide +kernel

/-- Square root of minus one exports as Lean's canonical quiet NaN. -/
theorem native32_sqrt_negative_one :
    (ExecFloat.Binary.toFloat32
      (ExecFloat.sqrt (ExecFloat.Binary.ofBits32 0xbf800000))).toBits = 0x7fc00000 := by
  rw [ExecFloat.Binary.toFloat32_sqrt]
  decide +kernel

/-- In a client of `Configured`, `rw` turns configured binary32 operations on imported words
back into native ones. -/
theorem native32_bridges_rewrite (x y : Float32) (hx : x.isFinite = true)
    (hy : y.isFinite = true) :
    (ExecFloat.Binary.ofFloat32 x + ExecFloat.Binary.ofFloat32 y : Binary32) =
        ExecFloat.Binary.ofFloat32 (x + y) ∧
      (ExecFloat.Binary.ofFloat32 x - ExecFloat.Binary.ofFloat32 y : Binary32) =
        ExecFloat.Binary.ofFloat32 (x - y) ∧
      (ExecFloat.Binary.ofFloat32 x * ExecFloat.Binary.ofFloat32 y : Binary32) =
        ExecFloat.Binary.ofFloat32 (x * y) ∧
      (ExecFloat.Binary.ofFloat32 x / ExecFloat.Binary.ofFloat32 y : Binary32) =
        ExecFloat.Binary.ofFloat32 (x / y) := by
  rw [← ExecFloat.Binary.ofFloat32_add_of_isFinite x y hx hy,
    ← ExecFloat.Binary.ofFloat32_sub_of_isFinite x y hx hy,
    ← ExecFloat.Binary.ofFloat32_mul_of_isFinite x y hx hy,
    ← ExecFloat.Binary.ofFloat32_div_of_isFinite x y hx hy]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The binary32 product bridge rewrites inside a finiteness condition. -/
theorem native32_isFinite_mul_rewrite (x y : Float32) (hx : x.isFinite = true)
    (hy : y.isFinite = true)
    (h : ExecFloat.Binary.isFinite (ExecFloat.Binary.ofFloat32 (x * y) : Binary32) = true) :
    ExecFloat.Binary.isFinite
      (ExecFloat.Binary.ofFloat32 x * ExecFloat.Binary.ofFloat32 y : Binary32) = true := by
  rw [← ExecFloat.Binary.ofFloat32_mul_of_isFinite x y hx hy]
  exact h

/-- In a client of `Configured`, `simp` turns configured binary64 operations on imported words
back into native ones. -/
theorem native64_bridges_simp (x y : Float) (hx : x.isFinite = true) (hy : y.isFinite = true) :
    (ExecFloat.Binary.ofFloat x + ExecFloat.Binary.ofFloat y : Binary64) =
        ExecFloat.Binary.ofFloat (x + y) ∧
      (ExecFloat.Binary.ofFloat x - ExecFloat.Binary.ofFloat y : Binary64) =
        ExecFloat.Binary.ofFloat (x - y) ∧
      (ExecFloat.Binary.ofFloat x * ExecFloat.Binary.ofFloat y : Binary64) =
        ExecFloat.Binary.ofFloat (x * y) ∧
      (ExecFloat.Binary.ofFloat x / ExecFloat.Binary.ofFloat y : Binary64) =
        ExecFloat.Binary.ofFloat (x / y) := by
  simp only [← ExecFloat.Binary.ofFloat_add_of_isFinite x y hx hy,
    ← ExecFloat.Binary.ofFloat_sub_of_isFinite x y hx hy,
    ← ExecFloat.Binary.ofFloat_mul_of_isFinite x y hx hy,
    ← ExecFloat.Binary.ofFloat_div_of_isFinite x y hx hy, and_self]

/-- In a client of `Configured`, `rw` exports a configured binary32 square root. -/
theorem native32_sqrt_rewrite (value : Binary32) :
    (ExecFloat.Binary.toFloat32 (ExecFloat.sqrt value)).toBits =
      (ExecFloat.Binary.toFloat32 value).sqrt.toBits := by
  rw [ExecFloat.Binary.toFloat32_sqrt]

/-! ## Comparisons and tests

Lean's comparison of two native values is FloatLib's comparison of their imports on every pair
of words: a NaN is unordered, the two zeros are equal, and the infinities are ordered by sign.
The kernel checks the three boundary cases on Lean's model itself.
-/

/-- Lean's unpacked comparison is `Model.compare` on every pair of binary32 words, and of every
other IEEE descriptor. -/
example (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x y : Model fmt) :
    (Model.toModel x).compare (Model.toModel y) = Model.compare x y :=
  Model.compare_toModel hfmt x y

/-- A NaN is below nothing, not even itself, in Lean's model. -/
example : (Float32.ofBits 0x7fc00000 < Float32.ofBits 0x7fc00000) = False := by
  rw [← ExecFloat.Binary.ofFloat32_lt_iff]
  decide +kernel

/-- The two zeros are equal under `==`. -/
example : (Float32.ofBits 0x80000000 == Float32.ofBits 0x00000000) = true := by
  rw [← ExecFloat.Binary.ofFloat32_beq]
  decide +kernel

/-- Negative infinity is below the least subnormal. -/
example : Float32.ofBits 0xff800000 < Float32.ofBits 0x00000001 := by
  rw [← ExecFloat.Binary.ofFloat32_lt_iff]
  decide +kernel

/-- The same order facts for binary64: `-0 ≤ +0`, and `1 < 2`. -/
example : Float.ofBits 0x8000000000000000 ≤ Float.ofBits 0 ∧
    Float.ofBits 0x3ff0000000000000 < Float.ofBits 0x4000000000000000 := by
  rw [← ExecFloat.Binary.ofFloat_le_iff, ← ExecFloat.Binary.ofFloat_lt_iff]
  decide +kernel

/-- `==` on binary64 is `==` on the imports. -/
example (x y : Float) :
    (x == y) = ((ExecFloat.Binary.ofFloat x : Binary64) == ExecFloat.Binary.ofFloat y) :=
  (ExecFloat.Binary.ofFloat_beq x y).symm

/-- Of finite native values, `x < y` is the order of the real values of the imports. -/
example {x y : Float32}
    (hx : ExecFloat.Binary.isFinite (ExecFloat.Binary.ofFloat32 x : Binary32) = true)
    (hy : ExecFloat.Binary.isFinite (ExecFloat.Binary.ofFloat32 y : Binary32) = true) :
    x < y ↔ ExecFloat.Binary.toReal (ExecFloat.Binary.ofFloat32 x : Binary32) <
      ExecFloat.Binary.toReal (ExecFloat.Binary.ofFloat32 y : Binary32) :=
  (ExecFloat.Binary.ofFloat32_lt_iff x y).symm.trans (ExecFloat.Binary.lt_iff_toReal_lt hx hy)

/-- And `x ≤ y` the weak order of the real values. -/
example {x y : Float32}
    (hx : ExecFloat.Binary.isFinite (ExecFloat.Binary.ofFloat32 x : Binary32) = true)
    (hy : ExecFloat.Binary.isFinite (ExecFloat.Binary.ofFloat32 y : Binary32) = true) :
    x ≤ y ↔ ExecFloat.Binary.toReal (ExecFloat.Binary.ofFloat32 x : Binary32) ≤
      ExecFloat.Binary.toReal (ExecFloat.Binary.ofFloat32 y : Binary32) :=
  (ExecFloat.Binary.ofFloat32_le_iff x y).symm.trans (ExecFloat.Binary.le_iff_toReal_le hx hy)

/-- Lean's NaN and infinity tests are the tests of the import, for both native types. -/
example (x : Float32) (y : Float) :
    x.isNaN = ExecFloat.Binary.isNaN (ExecFloat.Binary.ofFloat32 x : Binary32) ∧
      x.isInf = ExecFloat.Binary.isInfinite (ExecFloat.Binary.ofFloat32 x : Binary32) ∧
      y.isNaN = ExecFloat.Binary.isNaN (ExecFloat.Binary.ofFloat y : Binary64) ∧
      y.isInf = ExecFloat.Binary.isInfinite (ExecFloat.Binary.ofFloat y : Binary64) :=
  ⟨(ExecFloat.Binary.isNaN_ofFloat32 x).symm, (ExecFloat.Binary.isInfinite_ofFloat32 x).symm,
    (ExecFloat.Binary.isNaN_ofFloat y).symm, (ExecFloat.Binary.isInfinite_ofFloat y).symm⟩

/-- The unpacked value of the largest subnormal of binary32 is in canonical form at the least
exponent, with a significand below `2 ^ 23`. -/
example {sign : Float.Model.UnpackedFloat.Sign} {mantissa : Nat} {exponent : Int}
    {h : 0 < mantissa}
    (hx : Model.toModel (Model.ofNatBits (fmt := .binary32) 0x007fffff) =
      .finite sign mantissa exponent h) :
    mantissa < 2 ^ 24 ∧ (-149 : Int) ≤ exponent :=
  ⟨(Model.toModel_finite_bounds hx).1, (Model.toModel_finite_bounds hx).2.1⟩

/-- A NaN, an infinity and a zero unpack to Lean's NaN, infinity and zero. -/
example :
    Model.toModel (Model.ofNatBits (fmt := .binary32) 0x7fc00000) = .notANumber ∧
      Model.toModel (Model.ofNatBits (fmt := .binary32) 0xff800000) = .infinity .negative ∧
      Model.toModel (Model.ofNatBits (fmt := .binary32) 0x80000000) = .zero .negative := by
  refine ⟨Model.toModel_of_isNaN rfl _ (by decide +kernel), ?_, ?_⟩
  · rw [Model.toModel_of_isInfinite rfl _ (by decide +kernel)]
    exact congrArg Float.Model.UnpackedFloat.infinity (by decide +kernel)
  · rw [Model.toModel_of_isZero rfl _ (by decide +kernel)]
    exact congrArg Float.Model.UnpackedFloat.zero (by decide +kernel)

end FloatLibTests.Conformance.BinaryInterchange.NativeModel
