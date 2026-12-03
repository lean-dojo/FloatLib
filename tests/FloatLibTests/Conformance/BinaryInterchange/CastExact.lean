/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Exact
public import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog

/-!
# Exact conversion into a larger format

`FloatFormat.Extends src dst` is decided from the two descriptors. The first section decides it
for the pairs that widen exactly and for three pairs that do not, one for each of its conditions.
The second applies the theorems of `Conversion.Cast.Exact` to every finite value of a source
format, and the third checks words in the kernel: the largest finite value, the least subnormal
and a negative zero widen without rounding, and a value beyond the destination's range overflows.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.CastExact

open FloatLib.Floats.Formats.BinaryInterchange

/-! ## Deciding which formats extend which -/

example : FloatFormat.binary16.Extends .binary32 := by decide
example : FloatFormat.binary16.Extends .binary64 := by decide
example : FloatFormat.bfloat16.Extends .binary32 := by decide
example : FloatFormat.bfloat16.Extends .binary64 := by decide
example : FloatFormat.e4m3.Extends .binary32 := by decide
example : FloatFormat.e4m3.Extends .binary64 := by decide
example : FloatFormat.e5m2.Extends .binary32 := by decide
example : FloatFormat.e5m2.Extends .binary64 := by decide
example : FloatFormat.binary32.Extends .binary64 := by decide
example : FloatFormat.binary64.Extends .binary128 := by decide

-- The eight-bit formats into the sixteen-bit ones: E4M3 fits both, and E5M2 has the exponent
-- range of binary16 with less precision.
example : FloatFormat.e4m3.Extends .binary16 := by decide
example : FloatFormat.e5m2.Extends .binary16 := by decide
example : FloatFormat.e4m3.Extends .bfloat16 := by decide

-- Precision: binary16 has eleven significant bits and bfloat16 eight.
example : ¬FloatFormat.binary16.Extends .bfloat16 := by decide
-- The bottom of the grid: the least subnormal of bfloat16 is `2 ^ -133`, of binary16 `2 ^ -24`.
example : ¬FloatFormat.bfloat16.Extends .binary16 := by decide
-- The largest finite value: E5M2 reaches 57344 and E4M3 448, with one more bit of precision.
example : ¬FloatFormat.e5m2.Extends .e4m3 := by decide
example : ¬FloatFormat.binary32.Extends .binary16 := by decide

/-! ## Every finite value of the source -/

/-- A binary16 or bfloat16 value widens to binary32 with its real value, in every direction. -/
example (mode : Model.IEEERoundingMode) (x : Model .binary16) (hx : Model.isFinite x = true) :
    Model.toReal (Model.cast .binary16 .binary32 x mode) = Model.toReal x :=
  Model.cast_exact_of_extends (by decide) (by decide) mode hx

example (mode : Model.IEEERoundingMode) (x : Model .bfloat16) (hx : Model.isFinite x = true) :
    Model.toReal (Model.cast .bfloat16 .binary32 x mode) = Model.toReal x :=
  Model.cast_exact_of_extends (by decide) (by decide) mode hx

/-- E4M3 has no infinity and one NaN per sign: its finite values widen exactly all the same. -/
example (x : Model .e4m3) (hx : Model.isFinite x = true) :
    Model.isFinite (Model.cast .e4m3 .binary32 x) = true ∧
      Model.toReal (Model.cast .e4m3 .binary32 x) = Model.toReal x :=
  ⟨Model.isFinite_cast_of_extends (by decide) (by decide) .nearest hx,
    Model.cast_exact_of_extends (by decide) (by decide) .nearest hx⟩

/-- The direction of the cast does not matter, word for word. -/
example (x : Model .binary32) (hx : Model.isFinite x = true) :
    Model.cast .binary32 .binary64 x .towardZero = Model.cast .binary32 .binary64 x :=
  Model.cast_eq_cast_nearest_of_extends (by decide) (by decide) .towardZero hx

/-- Widening and narrowing back returns the word, signed zeros included. -/
example (x : Model .binary16) (hx : Model.isFinite x = true) :
    Model.cast .binary32 .binary16 (Model.cast .binary16 .binary32 x) = x :=
  Model.cast_cast_of_extends (by decide) (by decide) (by decide) .nearest .nearest hx

/-- The same from three separate facts about two formats, without deciding anything. -/
example {src dst : FloatFormat} (hsrc : src.isIEEE = true) (hdst : dst.isIEEE = true)
    (hfrac : src.fracWidth ≤ dst.fracWidth)
    (hmin : dst.minSubnormalExponent ≤ src.minSubnormalExponent)
    (hmax : Model.toReal (Model.posMaxFinite src) ≤ Model.toReal (Model.posMaxFinite dst))
    {x : Model src} (hx : Model.isFinite x = true) :
    Model.cast dst src (Model.cast src dst x) = x :=
  Model.cast_cast_of_extends ⟨hfrac, hmin, hmax⟩ hsrc hdst .nearest .nearest hx

/-- A narrowing cast rounds, and it is still monotone in every direction. -/
example (mode : Model.IEEERoundingMode) (x y : Model .binary16) (hx : Model.isFinite x = true)
    (hy : Model.isFinite y = true) (hxy : Model.toReal x ≤ Model.toReal y) :
    Model.toReal (Model.cast .binary16 .binary32 x mode) ≤
      Model.toReal (Model.cast .binary16 .binary32 y mode) :=
  Model.toReal_cast_mono (by decide) mode hx hy
    ((Model.abs_toReal_le_posMaxFinite_of_isFinite x hx).trans
      (show FloatFormat.binary16.Extends .binary32 by decide).2.2)
    ((Model.abs_toReal_le_posMaxFinite_of_isFinite y hy).trans
      (show FloatFormat.binary16.Extends .binary32 by decide).2.2) hxy

/-! ## Words -/

-- The largest finite binary16 value, 65504, and the least subnormal, `2 ^ -24`.
example : (Model.cast .binary16 .binary32 (Model.ofNatBits 0x7bff)).toNatBits = 0x477fe000 := by
  decide +kernel
example : (Model.cast .binary16 .binary32 (Model.ofNatBits 0x0001)).toNatBits = 0x33800000 := by
  decide +kernel

-- The largest finite E4M3 value, 448, and the largest finite bfloat16 value.
example : (Model.cast .e4m3 .binary32 (Model.ofNatBits 0x7e)).toNatBits = 0x43e00000 := by
  decide +kernel
example : (Model.cast .bfloat16 .binary32 (Model.ofNatBits 0x7f7f)).toNatBits = 0x7f7f0000 := by
  decide +kernel

-- A negative zero stays a negative zero, as `cast_of_isZero` says of every zero.
example : Model.cast .binary16 .binary32 (Model.ofNatBits 0x8000) .down =
    Model.zero .binary32 (Model.signBit (Model.ofNatBits (fmt := .binary16) 0x8000)) :=
  Model.cast_of_isZero .down (by decide +kernel)
example : (Model.cast .binary16 .binary32 (Model.ofNatBits 0x8000) .down).toNatBits =
    0x80000000 := by decide +kernel

-- Without the range condition the cast overflows: binary32 `1e30` into binary16 is `+∞`.
example : (Model.cast .binary32 .binary16 (Model.ofNatBits 0x7149f2ca)).toNatBits = 0x7c00 := by
  decide +kernel

end FloatLibTests.Conformance.BinaryInterchange.CastExact
