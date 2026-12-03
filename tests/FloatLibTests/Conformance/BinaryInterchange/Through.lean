/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Configured.KernelPath
public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Through
public import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog
public import FloatLib.Floats.Formats.OCP.FP8.KernelTables
public import FloatLib.Floats.ExecFloat.Backends.Kernel.Plumbing
public import FloatLib.Tactic.FloatDecide
public import FloatLib.Tactic.KernelShape

/-!
# Arithmetic through a wider format

Widen two operands, add or multiply them in the wider format, narrow the result: is that the
narrow operation? The first section holds the two products for which it is not, although the
wide format has `2 * p + 2` bits of precision, because its grid is too coarse at the bottom of
the range. The second section applies `Model.cast_add_cast` and `Model.cast_mul_cast` to the
pairs binary16 and bfloat16 through binary32, and E4M3 and E5M2 through binary16, whose premises
`decide` evaluates. The third section checks the two 8-bit formats on all 65,536 pairs of
words in the kernel, which adds the NaN and infinite operands to the theorems' finite ones.
The last section is about the real grids.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.Through

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.KernelPath
open FloatLib.Numerics (binaryRadix)

/-! ## Two products that round differently through a wider format -/

/-- A format with 5 bits of precision and the exponent range of binary16. -/
private abbrev narrow5 : FloatFormat := .ieee 5 4

/-- A format with 12 bits of precision, `2 * 5 + 2`, and the same exponent range. -/
private abbrev wide12 : FloatFormat := .ieee 5 11

/-- A format with 18 bits of precision, `2 * 8 + 2`, and the exponent range of bfloat16. -/
private abbrev wide18 : FloatFormat := .ieee 8 17

/-- The product of two words of `narrow`, computed in `wide` and narrowed. -/
private abbrev mulThrough (narrow wide : FloatFormat) (a b : Nat) : Nat :=
  (Model.cast wide narrow (Model.mul (Model.cast narrow wide (Model.ofNatBits a))
    (Model.cast narrow wide (Model.ofNatBits b)))).toNatBits

/-- The product of two words of `narrow`. -/
private abbrev mulDirect (narrow : FloatFormat) (a b : Nat) : Nat :=
  (Model.mul (Model.ofNatBits (fmt := narrow) a) (Model.ofNatBits b)).toNatBits

-- `19 * 2 ^ -14` times `27 * 2 ^ -14` is `2 ^ -19 + 2 ^ -28`, just above half the least
-- subnormal `2 ^ -18` of the 5-bit format: the product is that subnormal. With 12 bits and the
-- same exponent range the product rounds to the tie `2 ^ -19` first, and then to zero.
example : mulDirect narrow5 0x53 0x5B = 1 ∧ mulThrough narrow5 wide12 0x53 0x5B = 0 := by
  decide +kernel

-- `195 * 2 ^ -73` times `63 * 2 ^ -73` is just below one and a half least subnormals of
-- bfloat16: the product is one subnormal. With 18 bits and the same exponent range it rounds
-- to the tie first, and then to two subnormals.
example : mulDirect .bfloat16 0x1EC3 0x1DFC = 1 ∧
    mulThrough .bfloat16 wide18 0x1EC3 0x1DFC = 2 := by
  decide +kernel

-- Through binary32, whose grid is `2 ^ 16` times finer at the bottom, the same product agrees.
example : mulThrough .bfloat16 .binary32 0x1EC3 0x1DFC = 1 := by decide +kernel

-- The premise that excludes both: the least subnormal exponent of the wide format has to be
-- `2 * p` below the narrow one. It fails for the two pairs above and holds for bfloat16
-- through binary32, with equality.
example : ¬(wide12.minSubnormalExponent + 2 * ((narrow5.fracWidth + 1 : ℕ) : ℤ) ≤
      narrow5.minSubnormalExponent) ∧
    ¬(wide18.minSubnormalExponent + 2 * ((FloatFormat.bfloat16.fracWidth + 1 : ℕ) : ℤ) ≤
      FloatFormat.bfloat16.minSubnormalExponent) ∧
    FloatFormat.binary32.minSubnormalExponent +
        2 * ((FloatFormat.bfloat16.fracWidth + 1 : ℕ) : ℤ) =
      FloatFormat.bfloat16.minSubnormalExponent := by
  decide

/-! ## The pairs of a 16-bit reduction, from the theorems -/

/-- binary16 through binary32: a sum and a product of finite words. Binary32 has exactly the
`2 * 11 + 2` bits that the sum needs. -/
example {a b : Model .binary16} (ha : Model.isFinite a = true) (hb : Model.isFinite b = true) :
    Model.cast .binary32 .binary16
        (Model.add (Model.cast .binary16 .binary32 a) (Model.cast .binary16 .binary32 b)) =
      Model.add a b ∧
    Model.cast .binary32 .binary16
        (Model.mul (Model.cast .binary16 .binary32 a) (Model.cast .binary16 .binary32 b)) =
      Model.mul a b :=
  ⟨Model.cast_add_cast (by decide) (by decide) (by decide) ha hb,
    Model.cast_mul_cast (by decide) (by decide) (by decide) (by decide) ha hb⟩

/-- bfloat16 through binary32. The two formats have one exponent range, so a sum or a product
can overflow in binary32, and then it overflows in bfloat16. -/
example {a b : Model .bfloat16} (ha : Model.isFinite a = true) (hb : Model.isFinite b = true) :
    Model.cast .binary32 .bfloat16
        (Model.add (Model.cast .bfloat16 .binary32 a) (Model.cast .bfloat16 .binary32 b)) =
      Model.add a b ∧
    Model.cast .binary32 .bfloat16
        (Model.mul (Model.cast .bfloat16 .binary32 a) (Model.cast .bfloat16 .binary32 b)) =
      Model.mul a b :=
  ⟨Model.cast_add_cast (by decide) (by decide) (by decide) ha hb,
    Model.cast_mul_cast (by decide) (by decide) (by decide) (by decide) ha hb⟩

/-- E4M3 through binary16. E4M3 has no infinity: an overflowing result is its NaN on both
sides. -/
example {a b : Model .e4m3} (ha : Model.isFinite a = true) (hb : Model.isFinite b = true) :
    Model.cast .binary16 .e4m3
        (Model.add (Model.cast .e4m3 .binary16 a) (Model.cast .e4m3 .binary16 b)) =
      Model.add a b ∧
    Model.cast .binary16 .e4m3
        (Model.mul (Model.cast .e4m3 .binary16 a) (Model.cast .e4m3 .binary16 b)) =
      Model.mul a b :=
  ⟨Model.cast_add_cast (by decide) (by decide) (by decide) ha hb,
    Model.cast_mul_cast (by decide) (by decide) (by decide) (by decide) ha hb⟩

/-- E5M2 through binary16. -/
example {a b : Model .e5m2} (ha : Model.isFinite a = true) (hb : Model.isFinite b = true) :
    Model.cast .binary16 .e5m2
        (Model.add (Model.cast .e5m2 .binary16 a) (Model.cast .e5m2 .binary16 b)) =
      Model.add a b ∧
    Model.cast .binary16 .e5m2
        (Model.mul (Model.cast .e5m2 .binary16 a) (Model.cast .e5m2 .binary16 b)) =
      Model.mul a b :=
  ⟨Model.cast_add_cast (by decide) (by decide) (by decide) ha hb,
    Model.cast_mul_cast (by decide) (by decide) (by decide) (by decide) ha hb⟩

/-! ## The 8-bit formats on every pair of words -/

/-- An operation on two words of `narrow`, computed in binary16 and narrowed, on encodings. -/
private abbrev through (narrow : FloatFormat) (operation : Nat → Nat → Nat) (a b : Nat) : Nat :=
  KernelPath.cast FloatFormat.binary16 narrow .nearest
    (operation (KernelPath.cast narrow FloatFormat.binary16 .nearest a)
      (KernelPath.cast narrow FloatFormat.binary16 .nearest b))

/-- E4M3 sums through binary16 are E4M3 sums on all 65,536 pairs of words, the NaNs
included. -/
theorem e4m3_add_through : ∀ a b : Fin 256,
    KernelPath.cast FloatFormat.binary16 FloatFormat.e4m3 .nearest
        (KernelPath.add FloatFormat.binary16 .nearest
          (KernelPath.cast FloatFormat.e4m3 FloatFormat.binary16 .nearest a.val)
          (KernelPath.cast FloatFormat.e4m3 FloatFormat.binary16 .nearest b.val)) =
      KernelPath.add FloatFormat.e4m3 .nearest a.val b.val := by
  lane_decide

/-- E4M3 products through binary16 are E4M3 products on all pairs of words. -/
theorem e4m3_mul_through : ∀ a b : Fin 256,
    KernelPath.cast FloatFormat.binary16 FloatFormat.e4m3 .nearest
        (KernelPath.mul FloatFormat.binary16 .nearest
          (KernelPath.cast FloatFormat.e4m3 FloatFormat.binary16 .nearest a.val)
          (KernelPath.cast FloatFormat.e4m3 FloatFormat.binary16 .nearest b.val)) =
      KernelPath.mul FloatFormat.e4m3 .nearest a.val b.val := by
  lane_decide

/-- The same on words: for every two E4M3 words, finite or not, the sum through binary16 is
the E4M3 sum. -/
theorem e4m3_cast_add_cast (a b : Model .e4m3) :
    Model.cast .binary16 .e4m3
        (Model.add (Model.cast .e4m3 .binary16 a) (Model.cast .e4m3 .binary16 b)) =
      Model.add a b := by
  have ha : a.toNatBits < 256 := Model.toNatBits_lt_two_pow a
  have hb : b.toNatBits < 256 := Model.toNatBits_lt_two_pow b
  have h := e4m3_add_through ⟨a.toNatBits, ha⟩ ⟨b.toNatBits, hb⟩
  simp only [KernelPath.cast_eq_spec, KernelPath.add_eq_spec] at h
  rw [← Model.ofNatBits_toNatBits (Model.cast _ _ _), h, Model.ofNatBits_toNatBits]

/-- `value`, or zero when both encodings are NaNs of E5M2 (`0x7D` to `0x7F` with either
sign). -/
def unlessBothNaN (a b value : Nat) : Nat :=
  Bool.casesOn (motive := fun _ => Nat) (Nat.ble 125 (Nat.land a 127)) value
    (Bool.casesOn (motive := fun _ => Nat) (Nat.ble 125 (Nat.land b 127)) value 0)

/-- E5M2 sums through binary16 are E5M2 sums on all pairs of words that are not both NaNs:
the infinities and a single NaN are included. Two NaNs can return different payloads. -/
theorem e5m2_add_through : ∀ a b : Fin 256,
    unlessBothNaN a.val b.val
        (KernelPath.cast FloatFormat.binary16 FloatFormat.e5m2 .nearest
          (KernelPath.add FloatFormat.binary16 .nearest
            (KernelPath.cast FloatFormat.e5m2 FloatFormat.binary16 .nearest a.val)
            (KernelPath.cast FloatFormat.e5m2 FloatFormat.binary16 .nearest b.val))) =
      unlessBothNaN a.val b.val (KernelPath.add FloatFormat.e5m2 .nearest a.val b.val) := by
  lane_decide

/-- E5M2 products through binary16 are E5M2 products on all pairs that are not both NaNs. -/
theorem e5m2_mul_through : ∀ a b : Fin 256,
    unlessBothNaN a.val b.val
        (KernelPath.cast FloatFormat.binary16 FloatFormat.e5m2 .nearest
          (KernelPath.mul FloatFormat.binary16 .nearest
            (KernelPath.cast FloatFormat.e5m2 FloatFormat.binary16 .nearest a.val)
            (KernelPath.cast FloatFormat.e5m2 FloatFormat.binary16 .nearest b.val))) =
      unlessBothNaN a.val b.val (KernelPath.mul FloatFormat.e5m2 .nearest a.val b.val) := by
  lane_decide

-- Two E5M2 NaNs with different payloads: the sum keeps the payload of the first operand, and
-- through binary16 it does not.
example : (Model.add (Model.ofNatBits (fmt := .e5m2) 0x7E) (Model.ofNatBits 0x7D)).toNatBits ≠
    through .e5m2 (KernelPath.add FloatFormat.binary16 .nearest) 0x7E 0x7D := by
  decide +kernel

/-! ## The real grids -/

/-- A sum or a difference of two binary16 values, rounded to binary32 in any direction and then
to binary16, is their binary16 sum or difference. -/
example {a b : ℝ}
    (ha : Flocq.GenericRepresentable binaryRadix (Model.fexpOf .binary16) a)
    (hb : Flocq.GenericRepresentable binaryRadix (Model.fexpOf .binary16) b)
    (inner : Model.IEEERoundingMode) :
    Model.roundAt .binary16 (Model.roundAt .binary32 (a + b) inner) =
        Model.roundAt .binary16 (a + b) ∧
      Model.roundAt .binary16 (Model.roundAt .binary32 (a - b) inner) =
        Model.roundAt .binary16 (a - b) :=
  ⟨Model.roundAt_roundAt_add (by decide) (by decide) ha hb inner (.inl rfl),
    Model.roundAt_roundAt_sub (by decide) (by decide) ha hb inner (.inl rfl)⟩

/-- A product of two bfloat16 values through binary32, with ties away from zero in bfloat16. -/
example {a b : ℝ}
    (ha : Flocq.GenericRepresentable binaryRadix (Model.fexpOf .bfloat16) a)
    (hb : Flocq.GenericRepresentable binaryRadix (Model.fexpOf .bfloat16) b) :
    Model.roundAt .bfloat16 (Model.roundAt .binary32 (a * b)) .nearestAway =
      Model.roundAt .bfloat16 (a * b) .nearestAway :=
  Model.roundAt_roundAt_mul (by decide) (by decide) ha hb .nearest (.inr rfl)

/-- A real that is a binary32 value rounds to binary16 the same through binary32, in every
pair of directions: the general statement with the value itself as both ends. -/
example {x : ℝ} (hx : Flocq.GenericRepresentable binaryRadix (Model.fexpOf .binary32) x)
    (inner outer : Model.IEEERoundingMode) :
    Model.roundAt .binary16 (Model.roundAt .binary32 x inner) outer =
      Model.roundAt .binary16 x outer :=
  Model.roundAt_roundAt_of_mem_Icc .binary16 .binary32 hx hx le_rfl le_rfl inner outer
    fun z hz1 hz2 => by rw [le_antisymm hz2 hz1]

/-- Rounding an exact dyadic number to nearest meets the contract of one rounding in every
format, so two words that do are equal, and in a format with signed zeros the sign is kept. -/
example (fmt : FloatFormat) (d : FloatLib.Numerics.Dyadic) (value : Model fmt)
    (h : Model.RoundsTo fmt .nearest d.toReal d.negative value) :
    value = Model.roundDyadic fmt d ∧
      (fmt.supportsSignedZero = true → Model.signBit value = d.negative) :=
  ⟨h.unique (Model.roundDyadic_roundsTo fmt d),
    fun hfmt => by rw [h.unique (Model.roundDyadic_roundsTo fmt d),
      Model.signBit_roundDyadic hfmt d]⟩

/-- A difference of two finite E5M2 words through binary16 is the E5M2 difference: E5M2 has a
signed zero, and the premises of the sum hold. -/
example (a b : Model FloatFormat.e5m2) (ha : Model.isFinite a = true)
    (hb : Model.isFinite b = true) :
    Model.cast FloatFormat.binary16 FloatFormat.e5m2
        (Model.sub (Model.cast FloatFormat.e5m2 FloatFormat.binary16 a)
          (Model.cast FloatFormat.e5m2 FloatFormat.binary16 b)) = Model.sub a b :=
  Model.cast_sub_cast (by decide) (by decide) (by decide) (by decide) ha hb

end FloatLibTests.Conformance.BinaryInterchange.Through
