/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation
public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Exact
public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.NaN
public import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog
public import FloatLib.Floats.Formats.BinaryInterchange.Operations.Compare.Symmetry

/-!
# Operands exchanged, word for word

Addition, multiplication and the extrema return the same word when their operands change places,
and a NaN operand gives a NaN. These cases apply the theorems of
`Arithmetic.SignedSemantics.Commutation`, `Operations.Compare.Symmetry` and `Conversion.Cast.NaN`
at explicit words and check the words in the kernel.

The first section is the exception: with two NaN operands the left one is selected, so the two
orders may differ. The second is the exception of equal comparison: the two zeros compare equal and
are different words. Then come the cases the theorems cover: one NaN operand, infinities, zeros
of both signs, a rounding direction, a format without a signed zero, and a cast that overflows
into a format whose overflow result is a NaN, where a number does give a NaN.

The last section restates the theorems with more premises than they need, each as one
application of a theorem here.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.Symmetry

open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange

/-- A binary32 word. -/
private abbrev b32 (bits : Nat) : Model .binary32 := Model.ofNatBits bits

/-- An E4M3FNUZ word: one zero, and the encoding of the other zero is the NaN. -/
private abbrev fnuz (bits : Nat) : Model .e4m3fnuz := Model.ofNatBits bits

/-! ## The exception: two NaNs -/

-- Two quiet NaNs with payloads 1 and 2: the sum is the left operand, in either order.
example : (Model.add (b32 0x7fc00001) (b32 0x7fc00002)).toNatBits = 0x7fc00001 := by
  decide +kernel
example : (Model.add (b32 0x7fc00002) (b32 0x7fc00001)).toNatBits = 0x7fc00002 := by
  decide +kernel

-- So is the minimum.
example : (Model.minimum (b32 0x7fc00001) (b32 0x7fc00002)).toNatBits = 0x7fc00001 := by
  decide +kernel
example : (Model.minimum (b32 0x7fc00002) (b32 0x7fc00001)).toNatBits = 0x7fc00002 := by
  decide +kernel

/-! ## The exception of equal comparison: the two zeros -/

example : Model.compare (b32 0x00000000) (b32 0x80000000) = some .eq := by decide +kernel
example : (b32 0x00000000).toNatBits ≠ (b32 0x80000000).toNatBits := by decide +kernel

-- Any other two words that compare equal are one word: `1` against `1`.
example : b32 0x3f800000 = b32 0x3f800000 :=
  Model.eq_of_compare_eq_some_eq (by decide +kernel) (by decide +kernel)

/-! ## Sums and products -/

-- One NaN operand: both orders return it, quieted. Here a signaling NaN and `1`.
example : Model.add (b32 0x7f800001) (b32 0x3f800000) =
    Model.add (b32 0x3f800000) (b32 0x7f800001) :=
  Model.add_comm_of_not_isNaN _ _ (by decide +kernel)
example : (Model.add (b32 0x3f800000) (b32 0x7f800001)).toNatBits = 0x7fc00001 := by
  decide +kernel
example : Model.isNaN (Model.add (b32 0x3f800000) (b32 0x7f800001)) = true :=
  Model.isNaN_add_of_isNaN (.inr (by decide +kernel))

-- Two infinities of opposite signs: the invalid sum, in either order.
example : Model.add (b32 0x7f800000) (b32 0xff800000) =
    Model.add (b32 0xff800000) (b32 0x7f800000) :=
  Model.add_comm_of_not_isNaN _ _ (by decide +kernel)

-- Two zeros of opposite signs toward negative infinity: `-0` in either order.
example : Model.add (b32 0x00000000) (b32 0x80000000) (mode := .down) =
    Model.add (b32 0x80000000) (b32 0x00000000) (mode := .down) :=
  Model.add_comm_of_not_isNaN _ _ (by decide +kernel) .down
example : (Model.add (b32 0x80000000) (b32 0x00000000) (mode := .down)).toNatBits = 0x80000000 := by
  decide +kernel

-- An infinity times zero is invalid in either order, and `3 * (-inf)` is `-inf`.
example : Model.mul (b32 0x7f800000) (b32 0x00000000) =
    Model.mul (b32 0x00000000) (b32 0x7f800000) :=
  Model.mul_comm_of_not_isNaN _ _ (by decide +kernel)
example : Model.mul (b32 0x40400000) (b32 0xff800000) (mode := .up) =
    Model.mul (b32 0xff800000) (b32 0x40400000) (mode := .up) :=
  Model.mul_comm_of_not_isNaN _ _ (by decide +kernel) .up
example : (Model.mul (b32 0xff800000) (b32 0x40400000) (mode := .up)).toNatBits = 0xff800000 := by
  decide +kernel

-- A NaN operand of a difference and of a quotient.
example : Model.isNaN (Model.sub (b32 0x3f800000) (b32 0x7fc00000)) = true :=
  Model.isNaN_sub_of_isNaN (.inr (by decide +kernel))
example : Model.isNaN (Model.div (b32 0x7fc00000) (b32 0x3f800000) (mode := .towardZero)) = true :=
  Model.isNaN_div_of_isNaN (.inl (by decide +kernel)) .towardZero

/-! ## Comparison and the extrema -/

-- `1 < 2`, and exchanged `2 > 1`.
example : Model.compare (b32 0x40000000) (b32 0x3f800000) = some .gt := by
  rw [Model.compare_swap, show Model.compare (b32 0x3f800000) (b32 0x40000000) = some .lt by
    decide +kernel]
  rfl

-- The minimum of the two zeros is `-0` and the maximum `+0`, in either order.
example : Model.minimum (b32 0x80000000) (b32 0x00000000) =
    Model.minimum (b32 0x00000000) (b32 0x80000000) :=
  Model.minimum_comm _ _ (by decide +kernel)
example : (Model.minimum (b32 0x00000000) (b32 0x80000000)).toNatBits = 0x80000000 := by
  decide +kernel
example : (Model.maximum (b32 0x80000000) (b32 0x00000000)).toNatBits = 0x00000000 := by
  decide +kernel

-- The total order puts `-0` first, so the minimum is the operand it puts first.
example : Model.minimum (b32 0x00000000) (b32 0x80000000) = b32 0x80000000 := by
  rw [Model.minimum_eq_ite_totalOrder _ _ (by decide +kernel) (by decide +kernel)]
  decide +kernel

-- One NaN operand: `minimumNumber` returns the number, in either order.
example : Model.minimumNumber (b32 0x7fc00000) (b32 0x3f800000) =
    Model.minimumNumber (b32 0x3f800000) (b32 0x7fc00000) :=
  Model.minimumNumber_comm _ _ (by decide +kernel)
example : (Model.minimumNumber (b32 0x7fc00000) (b32 0x3f800000)).toNatBits = 0x3f800000 := by
  decide +kernel
example : Model.number? (Model.maximumNumber (b32 0x7fc00000) (b32 0x3f800000)) =
    some (b32 0x3f800000) := by
  rw [Model.number?_maximumNumber, Model.number?_of_isNaN (by decide +kernel),
    Model.number?_of_isNaN_eq_false (by decide +kernel)]
  rfl

-- A format without a signed zero: its one zero is the minimum of itself, and the total order
-- selects among its numbers as in every format.
example : Model.minimum (fnuz 0x00) (fnuz 0x00) = fnuz 0x00 := by
  rw [Model.minimum_eq_ite_totalOrder _ _ (by decide +kernel) (by decide +kernel)]
  decide +kernel
example : Model.maximum (fnuz 0x08) (fnuz 0x88) = fnuz 0x08 := by
  rw [Model.maximum_eq_ite_totalOrder _ _ (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-! ## Casts -/

-- A NaN stays a NaN, and a number stays a number, into an IEEE format.
example : Model.isNaN (Model.cast .binary32 .binary16 (b32 0x7fc00001)) = true := by
  rw [Model.isNaN_cast (by decide)]
  decide +kernel
example : Model.isNaN (Model.cast .binary32 .binary16 (b32 0x7f000000) .up) = false :=
  Model.isNaN_cast_eq_false (by decide) _ (by decide +kernel) .up

-- E4M3 has no infinity and delivers its NaN on overflow: the cast of `2 ^ 127` is a NaN, so the
-- statement about numbers is one about IEEE destinations.
example : Model.isNaN (Model.cast .binary32 .e4m3 (b32 0x7f000000)) = true := by decide +kernel
example : Model.isNaN (b32 0x7f000000) = false := by decide +kernel

/-! ## The same facts under more premises -/

section Caller

variable {fmt src dst : FloatFormat}

/-- Selection of the first of two values in an order given as a Boolean. -/
private def firstBy {α : Type} (le : α → α → Bool) (a b : α) : α := if le a b then a else b

example (x y : Model fmt) (h : ¬(Model.isNaN x = true ∧ Model.isNaN y = true)) :
    Model.chooseNaN2 x y = Model.chooseNaN2 y x :=
  Model.chooseNaN2_comm x y h

example {x y : Model fmt} (h : Model.isNaN x = true ∨ Model.isNaN y = true) :
    ∃ n, Model.chooseNaN2 x y = some n :=
  Option.isSome_iff_exists.1 ((Model.chooseNaN2_isSome_iff x y).2 h)

example {x y : Model fmt} (hx : Model.isInfinite x = true) (hy : Model.isInfinite y = true)
    (hs : Model.signBit x = Model.signBit y) : x = y :=
  Model.eq_of_isInfinite hx hy hs

example {x y : Model fmt} (hx : Model.isZero x = true) (hy : Model.isZero y = true)
    (hs : Model.signBit x = Model.signBit y) : x = y :=
  Model.eq_of_isZero hx hy hs

example (x y : Model fmt) (h : ¬(Model.isNaN x = true ∧ Model.isNaN y = true)) :
    Model.add x y = Model.add y x :=
  Model.add_comm_of_not_isNaN x y h

example (x y : Model fmt) (h : ¬(Model.isNaN x = true ∧ Model.isNaN y = true)) :
    Model.mul x y = Model.mul y x :=
  Model.mul_comm_of_not_isNaN x y h

example {x y : Model fmt} (hx : Model.isNaN x = true) :
    Model.isNaN (Model.add x y) = true ∧ Model.isNaN (Model.mul x y) = true :=
  ⟨Model.isNaN_add_of_isNaN (.inl hx), Model.isNaN_mul_of_isNaN (.inl hx)⟩

example (x y : Model fmt) (hx : Model.isNaN x = false) (hy : Model.isNaN y = false) :
    (Model.compareNonNaN x y hx hy).swap = Model.compareNonNaN y x hy hx :=
  Model.compareNonNaN_swap x y hx hy

example (x y : Model fmt) (hx : Model.isNaN x = false) (hy : Model.isNaN y = false)
    (h : Model.compareNonNaN x y hx hy = .eq)
    (hz : ¬(Model.isZero x = true ∧ Model.isZero y = true)) : x = y :=
  Model.eq_of_compareNonNaN_eq x y hx hy h hz

-- With neither operand a NaN: one operand that is no NaN is enough.
example (x y : Model fmt) (hx : Model.isNaN x = false) (_hy : Model.isNaN y = false) :
    Model.Internal.Value.minimum x y = Model.Internal.Value.minimum y x ∧
      Model.Internal.Value.maximum x y = Model.Internal.Value.maximum y x :=
  ⟨Model.minimum_comm x y (by simp [hx]), Model.maximum_comm x y (by simp [hx])⟩

example (x y : Model fmt) (h : ¬(Model.isNaN x = true ∧ Model.isNaN y = true)) :
    Model.minimumNumber x y = Model.minimumNumber y x ∧
      Model.maximumNumber x y = Model.maximumNumber y x :=
  ⟨Model.minimumNumber_comm x y h, Model.maximumNumber_comm x y h⟩

-- With a signed zero: the selection holds in every format.
example (_hfmt : fmt.supportsSignedZero = true) (x y : Model fmt) (hx : Model.isNaN x = false)
    (hy : Model.isNaN y = false) :
    Model.Internal.Value.minimum x y = (if Model.totalOrder x y then x else y) ∧
      Model.Internal.Value.maximum x y = (if Model.totalOrder x y then y else x) :=
  ⟨Model.minimum_eq_ite_totalOrder x y hx hy, Model.maximum_eq_ite_totalOrder x y hx hy⟩

example (_hfmt : fmt.supportsSignedZero = true) (x y : Model fmt) :
    Model.number? (Model.minimumNumber x y) =
        Option.merge (firstBy Model.totalOrder) (Model.number? x) (Model.number? y) ∧
      Model.number? (Model.maximumNumber x y) =
        Option.merge (firstBy fun a b => Model.totalOrder b a) (Model.number? x)
          (Model.number? y) :=
  ⟨Model.number?_minimumNumber x y, Model.number?_maximumNumber x y⟩

example (hdst : dst.isIEEE = true) (x : Model src) (hx : Model.isNaN x = false) :
    Model.isNaN (Model.cast src dst x) = false :=
  Model.isNaN_cast_eq_false hdst x hx

example (hdst : dst.isIEEE = true) {x y : Model src}
    (h : ¬(Model.isNaN x = true ∧ Model.isNaN y = true)) :
    ¬(Model.isNaN (Model.cast src dst x) = true ∧ Model.isNaN (Model.cast src dst y) = true) := by
  rwa [Model.isNaN_cast hdst, Model.isNaN_cast hdst]

example (hdst : dst.encoding ≠ .finite) {x : Model src} (hx : Model.isNaN x = true) :
    Model.isNaN (Model.cast src dst x) = true :=
  Model.isNaN_cast_of_isNaN hdst hx

-- With a nonzero operand: the round trip holds for zeros as well.
example (hsrc : src.isIEEE = true) (hdst : dst.isIEEE = true)
    (hfrac : src.fracWidth ≤ dst.fracWidth)
    (hmin : dst.minSubnormalExponent ≤ src.minSubnormalExponent)
    (hmax : Model.toReal (Model.posMaxFinite src) ≤ Model.toReal (Model.posMaxFinite dst))
    {a : Model src} (ha : Model.isFinite a = true) (_hz : Model.isZero a = false) :
    Model.cast dst src (Model.cast src dst a) = a :=
  Model.cast_cast_of_extends ⟨hfrac, hmin, hmax⟩ hsrc hdst .nearest .nearest ha

end Caller

end FloatLibTests.Conformance.BinaryInterchange.Symmetry
