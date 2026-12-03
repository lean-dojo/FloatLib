/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Negation
public import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog

/-!
# Negation and rounding, word for word

The operations commute with negation bit for bit, with the mirrored direction on the other side.
These cases apply each theorem of `Arithmetic.SignedSemantics.Negation` at explicit words and
check the words in the kernel: binary32, binary16, bfloat16, the eight-bit E4M3 and E5M2, whose
overflow results are a NaN and an infinity, and E4M3FNUZ and E5M2FNUZ, which have one zero.

The first section is the exception. Under nearest-even rounding an exact zero sum of operands
with opposite signs is `+0`, so `(-x) + (-y)` is `+0` and `-(x + y)` is `-0`: the equation
`(-x) + (-y) = -(x + y)` fails there, and holds again in the two infinity directions. The last
section is a format with one zero, where the equations hold for a zero sum and for `0 / 0` too,
and where the cast of the zero into a format with two zeros is the one exception.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.Negation

open FloatLib.Floats.Formats.BinaryInterchange

/-- A binary32 word. -/
private abbrev b32 (bits : Nat) : Model .binary32 := Model.ofNatBits bits

/-- A binary16 word. -/
private abbrev b16 (bits : Nat) : Model .binary16 := Model.ofNatBits bits

/-- An E4M3 word: no infinity, and one NaN per sign. -/
private abbrev e4m3 (bits : Nat) : Model .e4m3 := Model.ofNatBits bits

/-- An E5M2 word, an IEEE encoding in eight bits. -/
private abbrev e5m2 (bits : Nat) : Model .e5m2 := Model.ofNatBits bits

/-- An E4M3FNUZ word: one zero, and the encoding of the other zero is the NaN. -/
private abbrev e4m3fnuz (bits : Nat) : Model .e4m3fnuz := Model.ofNatBits bits

/-- An E5M2FNUZ word, with one zero as well. -/
private abbrev e5m2fnuz (bits : Nat) : Model .e5m2fnuz := Model.ofNatBits bits

/-! ## The exception: an exact zero sum of opposite signs -/

-- `1 + (-1)` is `+0` under nearest-even rounding, and so is `(-1) + 1`: the left side of the
-- equation is `+0` and the right side `-0`.
example : (Model.add (Model.neg (b32 0x3f800000)) (Model.neg (b32 0xbf800000))).toNatBits =
    0x00000000 := by decide +kernel
example : (Model.neg (Model.add (b32 0x3f800000) (b32 0xbf800000))).toNatBits =
    0x80000000 := by decide +kernel

-- The same sum in the two infinity directions, where the mirrored direction repairs the sign:
-- toward negative infinity both sides are `-0`, toward positive infinity both are `+0`.
example : Model.add (Model.neg (b32 0x3f800000)) (Model.neg (b32 0xbf800000)) (mode := .down) =
    Model.neg (Model.add (b32 0x3f800000) (b32 0xbf800000) (mode := .up)) :=
  Model.add_neg_neg .down (by decide +kernel) (by decide +kernel)
    (.inr (.inr (.inr (.inr rfl))))
example : (Model.add (Model.neg (b32 0x3f800000)) (Model.neg (b32 0xbf800000))
    (mode := .down)).toNatBits = 0x80000000 := by decide +kernel
example : (Model.add (Model.neg (b32 0x3f800000)) (Model.neg (b32 0xbf800000))
    (mode := .up)).toNatBits = 0x00000000 := by decide +kernel

-- Two zeros of one sign keep it, so the equation holds: `(+0) + (+0)` against `(-0) + (-0)`.
example : Model.add (Model.neg (b32 0)) (Model.neg (b32 0)) =
    Model.neg (Model.add (b32 0) (b32 0)) :=
  Model.add_neg_neg .nearest (by decide +kernel) (by decide +kernel)
    (.inr (.inr (.inl rfl)))
example : (Model.add (Model.neg (b32 0)) (Model.neg (b32 0))).toNatBits = 0x80000000 := by
  decide +kernel

/-! ## Sums and differences -/

-- `1.5 + 2.25 = 3.75`, and `(-1.5) + (-2.25) = -3.75`.
example : Model.add (Model.neg (b32 0x3fc00000)) (Model.neg (b32 0x40100000)) =
    Model.neg (Model.add (b32 0x3fc00000) (b32 0x40100000)) :=
  Model.add_neg_neg .nearest (by decide +kernel) (by decide +kernel)
    (.inr (.inr (.inl (by decide +kernel))))
example : (Model.add (Model.neg (b32 0x3fc00000)) (Model.neg (b32 0x40100000))).toNatBits =
    0xc0700000 := by decide +kernel

-- A rounded sum in binary16, toward positive infinity on the left and toward negative infinity
-- on the right: `1 + 2^-11` is not a binary16 value.
example : Model.add (Model.neg (b16 0x3c00)) (Model.neg (b16 0x1000)) (mode := .up) =
    Model.neg (Model.add (b16 0x3c00) (b16 0x1000) (mode := .down)) :=
  Model.add_neg_neg .up (by decide +kernel) (by decide +kernel)
    (.inr (.inr (.inl (by decide +kernel))))
example : (Model.add (Model.neg (b16 0x3c00)) (Model.neg (b16 0x1000)) (mode := .up)).toNatBits =
    0xbc00 := by decide +kernel
example : (Model.add (b16 0x3c00) (b16 0x1000) (mode := .up)).toNatBits = 0x3c01 := by
  decide +kernel

-- An overflowing sum in E4M3, whose overflow result is the NaN of the sign: `448 + 448`.
example : Model.add (Model.neg (e4m3 0x7e)) (Model.neg (e4m3 0x7e)) =
    Model.neg (Model.add (e4m3 0x7e) (e4m3 0x7e)) :=
  Model.add_neg_neg .nearest (by decide +kernel) (by decide +kernel)
    (.inr (.inr (.inl (by decide +kernel))))
example : (Model.add (Model.neg (e4m3 0x7e)) (Model.neg (e4m3 0x7e))).toNatBits = 0xff := by
  decide +kernel

-- A difference of operands with different sign bits: `1.5 - (-2.25)`.
example : Model.sub (Model.neg (b32 0x3fc00000)) (Model.neg (b32 0xc0100000)) =
    Model.neg (Model.sub (b32 0x3fc00000) (b32 0xc0100000)) :=
  Model.sub_neg_neg .nearest (by decide +kernel) (by decide +kernel)
    (.inr (.inr (.inl (by decide +kernel))))

/-! ## Products, quotients and fused multiply-add -/

-- A zero product carries the exclusive or of the signs, so there is no exception: `(-0) * 1`.
example : Model.mul (Model.neg (b32 0)) (b32 0x3f800000) =
    Model.neg (Model.mul (b32 0) (b32 0x3f800000)) :=
  Model.mul_neg_left .nearest (by decide +kernel) (by decide +kernel)
example : (Model.mul (Model.neg (b32 0)) (b32 0x3f800000)).toNatBits = 0x80000000 := by
  decide +kernel

-- An overflowing product in E5M2 is an infinity of the sign of the product: `57344 * 2`.
example : Model.mul (e5m2 0x7b) (Model.neg (e5m2 0x40)) =
    Model.neg (Model.mul (e5m2 0x7b) (e5m2 0x40)) :=
  Model.mul_neg_right .nearest (by decide +kernel) (by decide +kernel)
example : (Model.mul (e5m2 0x7b) (Model.neg (e5m2 0x40))).toNatBits = 0xfc := by decide +kernel

-- `1 / 3` toward zero, and a nonzero value over zero.
example : Model.div (Model.neg (b32 0x3f800000)) (b32 0x40400000) (mode := .towardZero) =
    Model.neg (Model.div (b32 0x3f800000) (b32 0x40400000) (mode := .towardZero)) :=
  Model.div_neg_left .towardZero (by decide +kernel) (by decide +kernel)
    (.inr (.inl (by decide +kernel)))
example : Model.div (b32 0x3f800000) (Model.neg (b32 0)) =
    Model.neg (Model.div (b32 0x3f800000) (b32 0)) :=
  Model.div_neg_right .nearest (by decide +kernel) (by decide +kernel)
    (.inr (.inl (by decide +kernel)))
example : (Model.div (b32 0x3f800000) (Model.neg (b32 0))).toNatBits = 0xff800000 := by
  decide +kernel

-- `1.5 * 2.25 + 1` with one rounding, negated through the first or the second factor.
example : Model.fma (Model.neg (b32 0x3fc00000)) (b32 0x40100000) (Model.neg (b32 0x3f800000)) =
    Model.neg (Model.fma (b32 0x3fc00000) (b32 0x40100000) (b32 0x3f800000)) :=
  Model.fma_neg_left .nearest (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (.inr (.inr (.inl (by decide +kernel))))
example : Model.fma (b32 0x3fc00000) (Model.neg (b32 0x40100000)) (Model.neg (b32 0x3f800000)) =
    Model.neg (Model.fma (b32 0x3fc00000) (b32 0x40100000) (b32 0x3f800000)) :=
  Model.fma_neg_right .nearest (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (.inr (.inr (.inl (by decide +kernel))))

/-! ## Conversions -/

-- binary32 `0.1` narrowed to binary16 upward, and its negation narrowed downward.
example : Model.cast .binary32 .binary16 (Model.neg (b32 0x3dcccccd)) .down =
    Model.neg (Model.cast .binary32 .binary16 (b32 0x3dcccccd) .up) :=
  Model.cast_neg .down (by decide +kernel) (.inl (by decide))
example : (Model.cast .binary32 .binary16 (Model.neg (b32 0x3dcccccd)) .down).toNatBits =
    0xae67 := by decide +kernel

-- A binary16 value widened to binary32, and a binary32 value beyond the range of E4M3.
example : Model.cast .binary16 .binary32 (Model.neg (b16 0x3e00)) =
    Model.neg (Model.cast .binary16 .binary32 (b16 0x3e00)) :=
  Model.cast_neg .nearest (by decide +kernel) (.inl (by decide))
example : Model.cast .binary32 .e4m3 (Model.neg (b32 0x447a0000)) =
    Model.neg (Model.cast .binary32 .e4m3 (b32 0x447a0000)) :=
  Model.cast_neg .nearest (by decide +kernel) (.inl (by decide))

/-! ## Formats with one zero -/

-- `1 + (-1)` in E4M3FNUZ: the zero sum is the one zero, which negation keeps, so the equation
-- holds to nearest, where a format with two zeros has its exception.
example : Model.add (Model.neg (e4m3fnuz 0x40)) (Model.neg (e4m3fnuz 0xc0)) =
    Model.neg (Model.add (e4m3fnuz 0x40) (e4m3fnuz 0xc0)) :=
  Model.add_neg_neg .nearest (by decide +kernel) (by decide +kernel) (.inl (by decide))
example : (Model.add (Model.neg (e4m3fnuz 0x40)) (Model.neg (e4m3fnuz 0xc0))).toNatBits = 0x00 := by
  decide +kernel

-- The zero as an operand: negation keeps it, and `0 * 1` is the zero either way.
example : (Model.neg (e4m3fnuz 0x00)).toNatBits = 0x00 := by decide +kernel
example : Model.mul (Model.neg (e4m3fnuz 0x00)) (e4m3fnuz 0x40) =
    Model.neg (Model.mul (e4m3fnuz 0x00) (e4m3fnuz 0x40)) :=
  Model.mul_neg_left .nearest (by decide +kernel) (by decide +kernel)
example : Model.sub (Model.neg (e4m3fnuz 0x00)) (Model.neg (e4m3fnuz 0x40)) (mode := .down) =
    Model.neg (Model.sub (e4m3fnuz 0x00) (e4m3fnuz 0x40) (mode := .up)) :=
  Model.sub_neg_neg .down (by decide +kernel) (by decide +kernel) (.inl (by decide))

-- `0 / 0` is the NaN, which negation keeps: no exception either.
example : Model.div (Model.neg (e4m3fnuz 0x00)) (e4m3fnuz 0x00) =
    Model.neg (Model.div (e4m3fnuz 0x00) (e4m3fnuz 0x00)) :=
  Model.div_neg_left .nearest (by decide +kernel) (by decide +kernel) (.inl (by decide))
example : (Model.div (Model.neg (e4m3fnuz 0x00)) (e4m3fnuz 0x00)).toNatBits = 0x80 := by
  decide +kernel

-- An overflowing product in E5M2FNUZ is the NaN for both signs, and a rounded quotient and a
-- fused multiply-add with a zero addend follow the same equations.
example : Model.mul (e5m2fnuz 0x7f) (Model.neg (e5m2fnuz 0x7f)) =
    Model.neg (Model.mul (e5m2fnuz 0x7f) (e5m2fnuz 0x7f)) :=
  Model.mul_neg_right .nearest (by decide +kernel) (by decide +kernel)
example : (Model.mul (e5m2fnuz 0x7f) (Model.neg (e5m2fnuz 0x7f))).toNatBits = 0x80 := by
  decide +kernel
example : Model.div (e5m2fnuz 0x40) (Model.neg (e5m2fnuz 0x46)) (mode := .up) =
    Model.neg (Model.div (e5m2fnuz 0x40) (e5m2fnuz 0x46) (mode := .down)) :=
  Model.div_neg_right .up (by decide +kernel) (by decide +kernel) (.inl (by decide))
example : Model.fma (Model.neg (e5m2fnuz 0x41)) (e5m2fnuz 0x42) (Model.neg (e5m2fnuz 0x00)) =
    Model.neg (Model.fma (e5m2fnuz 0x41) (e5m2fnuz 0x42) (e5m2fnuz 0x00)) :=
  Model.fma_neg_left .nearest (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (.inl (by decide))

-- Between two formats with one zero the cast commutes with negation at the zero as well.
example : Model.cast .e4m3fnuz .e5m2fnuz (Model.neg (e4m3fnuz 0x00)) =
    Model.neg (Model.cast .e4m3fnuz .e5m2fnuz (e4m3fnuz 0x00)) :=
  Model.cast_neg .nearest (by decide +kernel) (.inr (.inl (by decide)))
example : Model.cast .binary32 .e4m3fnuz (Model.neg (b32 0x3dcccccd)) .up =
    Model.neg (Model.cast .binary32 .e4m3fnuz (b32 0x3dcccccd) .down) :=
  Model.cast_neg .up (by decide +kernel) (.inl (by decide))

-- The exception: the zero of E4M3FNUZ cast into binary32. Negation keeps the operand, so the
-- cast is `+0`, and the negated cast is `-0`. A nonzero operand has no exception.
example : (Model.cast .e4m3fnuz .binary32 (Model.neg (e4m3fnuz 0x00))).toNatBits =
    0x00000000 := by decide +kernel
example : (Model.neg (Model.cast .e4m3fnuz .binary32 (e4m3fnuz 0x00))).toNatBits =
    0x80000000 := by decide +kernel
example : Model.cast .e4m3fnuz .binary32 (Model.neg (e4m3fnuz 0x40)) =
    Model.neg (Model.cast .e4m3fnuz .binary32 (e4m3fnuz 0x40)) :=
  Model.cast_neg .nearest (by decide +kernel) (.inr (.inr (by decide +kernel)))

end FloatLibTests.Conformance.BinaryInterchange.Negation
