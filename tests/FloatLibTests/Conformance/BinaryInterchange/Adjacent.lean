/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Adjacent
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.CopySign
public import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog

/-!
# The real values of `nextUp`, `nextDown` and `copySign`

The first section checks words in the kernel: the neighbours of `1` and of the zeros in binary32,
the two ends of the finite range, and `copySign` under a negative zero. The largest finite value
is where `nextUp` leaves the finite range, which is why `Model.isFinite_nextUp_of_lt` asks for a
value strictly below it. The second section applies the theorems of `Analysis.Adjacent` and
`SignedSemantics.CopySign` at those words and in an encoding without signed zeros.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.Adjacent

open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (binaryRadix)

/-- A binary32 word. -/
private abbrev b32 (bits : Nat) : Model .binary32 := Model.ofNatBits bits

/-- `1` in binary32. -/
private abbrev one : Model .binary32 := b32 0x3f800000

/-! ## Words -/

-- Above `1` the next value is one ulp away, below it half an ulp: `1` is a power of two.
example : (Model.nextUp one).toNatBits = 0x3f800001 := by decide +kernel
example : (Model.nextDown one).toNatBits = 0x3f7fffff := by decide +kernel

-- Both zeros step to the least subnormal of the direction, and it steps back to a zero.
example : (Model.nextUp (b32 0x80000000)).toNatBits = 0x00000001 := by decide +kernel
example : (Model.nextDown (b32 0x00000000)).toNatBits = 0x80000001 := by decide +kernel
example : (Model.nextUp (b32 0x80000001)).toNatBits = 0x80000000 := by decide +kernel

-- At the largest finite value `nextUp` leaves the finite range, and `nextDown` at its negation.
example : Model.isFinite (Model.nextUp (Model.posMaxFinite .binary32)) = false := by
  decide +kernel
example : Model.isFinite (Model.nextDown (Model.negMaxFinite .binary32)) = false := by
  decide +kernel

-- `copySign 3 (-0) = -3`: the sign that counts is the sign bit, also of a zero.
example : (Model.copySign (b32 0x40400000) (b32 0x80000000)).toNatBits = 0xc0400000 := by
  decide +kernel

-- Without signed zeros the zero keeps its word under a negative sign source.
example : Model.copySign (Model.ofNatBits (fmt := .e4m3fnuz) 0x00)
    (Model.ofNatBits (fmt := .e4m3fnuz) 0x81) = Model.ofNatBits 0x00 := by decide +kernel

/-! ## The theorems -/

/-- The next word above `1` has the value of the successor of `1` on the binary32 grid. -/
example : Model.toReal (Model.nextUp one) =
    Flocq.succ (β := binaryRadix) (fexp := Model.fexpOf .binary32) (Model.toReal one) :=
  Model.toReal_nextUp rfl (by decide +kernel) (by decide +kernel)

/-- The next word below `1` has the value of its predecessor. -/
example : Model.toReal (Model.nextDown one) =
    Flocq.pred (β := binaryRadix) (fexp := Model.fexpOf .binary32) (Model.toReal one) :=
  Model.toReal_nextDown rfl (by decide +kernel) (by decide +kernel)

/-- A negative zero steps up to a value strictly above zero. -/
example : Model.toReal (b32 0x80000000) < Model.toReal (Model.nextUp (b32 0x80000000)) :=
  Model.toReal_lt_toReal_nextUp rfl (by decide +kernel) (by decide +kernel)

/-- Every finite binary32 value other than the largest has a finite `nextUp`. -/
example (x : Model .binary32) (hx : Model.isFinite x = true)
    (hlt : Model.toReal x < Model.toReal (Model.posMaxFinite .binary32)) :
    |Model.toReal (Model.nextUp x) - Model.toReal x| ≤ Model.ulpAt .binary32 (Model.toReal x) :=
  Model.abs_toReal_nextUp_sub_le rfl hx (Model.isFinite_nextUp_of_lt hx hlt)

/-- The same below, for every finite value other than the most negative. -/
example (x : Model .binary32) (hx : Model.isFinite x = true)
    (hlt : -Model.toReal (Model.posMaxFinite .binary32) < Model.toReal x) :
    |Model.toReal (Model.nextDown x) - Model.toReal x| ≤ Model.ulpAt .binary32 (Model.toReal x) :=
  Model.abs_toReal_nextDown_sub_le rfl hx (Model.isFinite_nextDown_of_lt hx hlt)

/-- `copySign` keeps the magnitude in every format, for every word. -/
example (fmt : FloatFormat) (x y : Model fmt) :
    |Model.toReal (Model.copySign x y)| = |Model.toReal x| :=
  Model.abs_toReal_copySign x y

/-- Under a sign source with a set sign bit the value is minus the magnitude, in an encoding
without signed zeros too. -/
example (x y : Model .e4m3fnuz) (hx : Model.isFinite x = true) (hy : Model.signBit y = true) :
    Model.toReal (Model.copySign x y) = -|Model.toReal x| := by
  rw [Model.toReal_copySign x y hx, ite_eq_left hy]

/-- The two sign bits compared as Booleans: the value of `x` or its negation. -/
example (fmt : FloatFormat) (x y : Model fmt) (hx : Model.isFinite x = true) :
    Model.toReal (Model.copySign x y) =
      if Model.signBit x == Model.signBit y then Model.toReal x else -Model.toReal x := by
  simpa using Model.toReal_copySign_eq_ite x y hx

end FloatLibTests.Conformance.BinaryInterchange.Adjacent
