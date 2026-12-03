/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Configured
public import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog
public import FloatLib.Floats.Formats.IEEE754.Native.Literal

/-!
# Lean's scientific literals are decimals rounded once

A scientific literal of `Float32` or `Float` imports as the literal of `Binary32` or `Binary64`,
which is the decimal `m * 10 ^ ±e` rounded once to nearest even. These cases apply
`ExecFloat.Binary.ofFloat32_ofScientific` and `ofFloat_ofScientific` at explicit literals on
each path that Lean takes: the product or the quotient by an entry of its table of powers of
ten, its model for a long mantissa or exponent, and the two cutoffs of the model. The kernel
checks the words.

Then come the general law, `Model.ofModel_ofScientific`, at another format, its premise on the
fraction width with a format where Lean's model returns `+0` for `1e-5`, and the theorems the
law rests on: a rounded product or quotient is the conversion of the exact rational result,
with the sign of an exact zero as the one exception.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.NativeLiteral

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A binary32 word. -/
private abbrev b32 (bits : Nat) : Model .binary32 := Model.ofNatBits bits

/-- The bits of a binary32 value. -/
private abbrev bits32 (value : Binary32) : Nat := (ExecFloat.Binary.toModel value).toNatBits

/-- The bits of a binary64 value. -/
private abbrev bits64 (value : Binary64) : Nat := (ExecFloat.Binary.toModel value).toNatBits

local notation "single " x => (ExecFloat.Binary.ofFloat32 x : Binary32)

local notation "double " x => (ExecFloat.Binary.ofFloat x : Binary64)

/-! ## Literals of the native types -/

-- `0.1`: a short mantissa and exponent, so a quotient by the table's `10`.
example : bits32 (single (Float32.ofScientific 1 true 1)) = 0x3dcccccd := by
  rw [ExecFloat.Binary.ofFloat32_ofScientific]
  decide +kernel

-- `250.0`: a product by the table's `10`.
example : bits32 (single (Float32.ofScientific 25 false 1)) = 0x437a0000 := by
  rw [ExecFloat.Binary.ofFloat32_ofScientific]
  decide +kernel

-- `123456.789`: a mantissa above `2 ^ 23`, so Lean's model divides `123456789` by `1000`.
example : bits32 (single (Float32.ofScientific 123456789 true 3)) = 0x47f12065 := by
  rw [ExecFloat.Binary.ofFloat32_ofScientific]
  decide +kernel

-- `1e39` is beyond the range: the model's product rounds to `+inf`.
example : bits32 (single (Float32.ofScientific 1 false 39)) = 0x7f800000 := by
  rw [ExecFloat.Binary.ofFloat32_ofScientific]
  decide +kernel

-- `1e300` is beyond the model's upper cutoff, which returns `+inf` without the power of ten.
example : bits32 (single (Float32.ofScientific 1 false 300)) = 0x7f800000 := by
  rw [ExecFloat.Binary.ofFloat32_ofScientific]
  decide +kernel

-- `1e-45` is above half the least subnormal and rounds to it; `1e-46` is below and rounds to `+0`.
example : bits32 (single (Float32.ofScientific 1 true 45)) = 0x00000001 := by
  rw [ExecFloat.Binary.ofFloat32_ofScientific]
  decide +kernel
example : bits32 (single (Float32.ofScientific 1 true 46)) = 0x00000000 := by
  rw [ExecFloat.Binary.ofFloat32_ofScientific]
  decide +kernel

-- `1e-300` is below the model's lower cutoff, which returns `+0`.
example : bits32 (single (Float32.ofScientific 1 true 300)) = 0x00000000 := by
  rw [ExecFloat.Binary.ofFloat32_ofScientific]
  decide +kernel

-- The literal `0.1` of `Float32` is that application, and likewise for `Float`.
example : (0.1 : Float32) = Float32.ofScientific 1 true 1 := rfl
example : bits64 (double (Float.ofScientific 1 true 1)) = 0x3fb999999999999a := by
  rw [ExecFloat.Binary.ofFloat_ofScientific]
  decide +kernel

example (m : Nat) (s : Bool) (e : Nat) :
    (double (Float.ofScientific m s e)) = OfScientific.ofScientific m s e :=
  ExecFloat.Binary.ofFloat_ofScientific m s e

-- The short path starts from the conversion of an unsigned integer.
example (n : UInt64) : ExecFloat.Binary.toModel (single n.toFloat32) =
    Model.ofRat .binary32 (n.toNat : ℚ) :=
  ExecFloat.Binary.toModel_ofFloat32_ofUInt64 n
example (n : UInt64) : ExecFloat.Binary.toModel (double n.toFloat) =
    Model.ofRat .binary64 (n.toNat : ℚ) :=
  ExecFloat.Binary.toModel_ofFloat_ofUInt64 n

/-! ## Every IEEE descriptor with enough exponent width -/

-- Binary16: the model's literal is the decimal rounded once, for every mantissa and exponent.
example (m : Nat) (e : Int) :
    Model.ofModel .binary16
        (Float.Model.UnpackedFloat.ofScientific (FloatFormat.toModel .binary16) m e) =
      Model.ofRat .binary16 ((m : ℚ) * 10 ^ e) :=
  Model.ofModel_ofScientific (by decide) (by decide) m e

/-- An IEEE descriptor with exponent width 2 and fraction width 100: its exponents are `0` and
`1`, and its subnormals reach down to `2 ^ -100`. -/
private def wideFraction : FloatFormat where
  expWidth := 2
  fracWidth := 100
  exponentBias := 1
  encoding := .ieee
  exponentBias_pos := by decide
  exponentBias_le_maxFinite := by decide

-- It is an IEEE descriptor, and its fraction is wider than twice `2 ^ expWidth`.
example : wideFraction.isIEEE = true ∧ ¬wideFraction.fracWidth ≤ 2 * 2 ^ wideFraction.expWidth := by
  decide

-- There Lean's model cuts `1e-5` off to `+0`, and the decimal rounded once is not zero.
example : Model.ofModel wideFraction
    (Float.Model.UnpackedFloat.ofScientific (FloatFormat.toModel wideFraction) 1 (-5)) =
      Model.posZero wideFraction := by
  decide +kernel
example : Model.isZero (Model.ofRat wideFraction ((1 : ℚ) / 100000)) = false := by
  decide +kernel

/-! ## The exact rational result, rounded once -/

-- `3 * 0.1f`: the product is the conversion of `3 * (13421773 / 134217728)`.
example : Model.mul (b32 0x40400000) (b32 0x3dcccccd) =
    Model.ofRat .binary32 (3 * (13421773 / 134217728)) :=
  Model.mul_eq_ofRat (by decide +kernel) (by decide +kernel) fun h => absurd h (by norm_num)

-- `1 / 3`: the quotient is the conversion of `1 / 3`.
example : Model.div (b32 0x3f800000) (b32 0x40400000) = Model.ofRat .binary32 (1 / 3) :=
  Model.div_eq_ofRat rfl (by decide +kernel) (by decide +kernel) (by norm_num)
    fun h => absurd h (by norm_num)

-- An exact zero product has the exclusive or of the sign bits: `-0 * 3` is `-0`, and the
-- conversion of zero is `+0`. So the statement asks for equal sign bits at a zero.
example : (Model.mul (b32 0x80000000) (b32 0x40400000)).toNatBits = 0x80000000 := by
  decide +kernel
example : Model.ofRat .binary32 0 = Model.posZero .binary32 := Model.ofRat_zero _

-- A negative rational that rounds to zero keeps its sign.
example : Model.signBit (Model.ofRat .binary32 (-1 / 10 ^ 50)) = true := by
  rw [Model.signBit_ofRat rfl]
  norm_num

-- A dyadic number and a rational with a common factor, for every descriptor.
example (fmt : FloatFormat) : Model.roundDyadic fmt ⟨false, 3, -1⟩ = Model.ofRat fmt (3 / 2) := by
  rw [Model.roundDyadic_eq_ofRat fmt _ fun h => absurd h (by decide)]
  norm_num [FloatLib.Numerics.Dyadic.toRat, FloatLib.Numerics.Dyadic.signedSignificand,
    Rat.ofInt_eq_cast]
example (fmt : FloatFormat) : Model.roundRat fmt true 6 4 = Model.ofRat fmt (-(3 / 2)) := by
  rw [Model.roundRat_eq_ofRat fmt true 6 4 (by decide) fun h => absurd h (by decide)]
  norm_num

-- A natural number up to `2 ^ p` converts to itself, and has a finite word.
example : Model.toRat? (Model.ofRat .binary32 ((16777216 : ℕ) : ℚ)) = some ((16777216 : ℕ) : ℚ) :=
  Model.toRat?_ofRat_natCast rfl _ (by norm_num [FloatFormat.binary32])
    (by
      have h := Model.cast_toRat_eq_toReal (Model.posMaxFinite .binary32)
      rw [show Model.toRat? (Model.posMaxFinite .binary32) = some (2 ^ 128 - 2 ^ 104) by
        decide +kernel] at h
      rw [← h]
      norm_num)
example {x : Model .binary32} {q : ℚ} (h : Model.toRat? x = some q) : Model.isFinite x = true :=
  Model.isFinite_of_toRat?_eq_some h

end FloatLibTests.Conformance.BinaryInterchange.NativeLiteral
