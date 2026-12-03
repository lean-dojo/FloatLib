/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Complex.Elementary.Roundoff
public import FloatLib.Floats.Formats.BinaryInterchange.Complex.Roundoff
public import FloatLib.Tactic.Roundoff

/-!
# The complex sigmoid function at named formats

`ExecComplex.sigmoid` rounds each part of `1 / (1 + exp (-w))` once, for every IEEE descriptor,
every rounding direction and every finite argument. This module states that at named formats
and evaluates values in Lean's kernel.

* The parts in binary32 and binary64 are the roundings of the parts of
  `v = 1 / (1 + exp (-w))`, and a finite result to nearest is within `u ‖v‖ + √2 η` of `v`.
* Values: `sigmoid (1 + i)`, `sigmoid (-1 + i)` and `sigmoid (2 - 3 i)` in binary32, and in
  binary64 `sigmoid (-700 + i)`, of the size of `exp (-700)`.
* A result in the subnormal range, `sigmoid (-100 + i)` in binary32, and one below it:
  `sigmoid (-745 + 3 i)` in binary64 is the least negative number and a zero.
* At a subnormal argument the result lies next to `1 / 2 + z / 4`, and a directed rounding tells
  on which side of `1 / 2` its real part is.
* Special values: an infinite real part, a NaN, and the imaginary axis at infinity.
* `roundoff` bounds a part of a program that calls `sigmoid`, and of the closed form
  `sigmoid z * (1 - sigmoid z)` of its derivative.

The kernel evaluates `sigmoid` at the listed words. The instances are single values, and the
theorems they instantiate hold for all finite arguments of an IEEE descriptor.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.ComplexSigmoid

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics ExecComplex

/-! ## The theorems at named formats -/

/-- In binary32 and every direction, each part of `sigmoid` is the rounding of the part of
`1 / (1 + exp (-w))`. -/
example (z : ExecComplex FloatFormat.binary32) (hz : isFinite z = true)
    (mode : Model.IEEERoundingMode) :
    (sigmoid z mode).re = Model.roundReal FloatFormat.binary32 mode
        ((1 + Complex.exp (-toComplex z))⁻¹).re (sigmoidExact z).reZero ∧
      (sigmoid z mode).im = Model.roundReal FloatFormat.binary32 mode
        ((1 + Complex.exp (-toComplex z))⁻¹).im (sigmoidExact z).imZero := by
  rw [sigmoid_eq (by decide) hz mode, Exact.round, sigmoidExact_value hz]
  exact ⟨rfl, rfl⟩

/-- In binary64 a finite `sigmoid` to nearest is within `u ‖w‖ + √2 η` of the exact value
`w`. -/
example (z : ExecComplex FloatFormat.binary64) (hz : isFinite z = true)
    (hfinite : isFinite (sigmoid z) = true) :
    ‖toComplex (sigmoid z) - (1 + Complex.exp (-toComplex z))⁻¹‖ ≤
      Model.unitRoundoffIn FloatFormat.binary64 .nearest *
          ‖(1 + Complex.exp (-toComplex z))⁻¹‖ +
        √2 * Model.underflowErrorIn FloatFormat.binary64 .nearest := by
  rw [sigmoid_eq (by decide) hz] at hfinite ⊢
  rw [← sigmoidExact_value hz]
  exact Exact.norm_toComplex_round_sub_le (by decide) (Or.inl rfl) (sigmoidExact z) hfinite

/-- In bfloat16, rounding to nearest, `sigmoid` commutes with conjugation at every argument, a
NaN or an infinity included. -/
example (z : ExecComplex FloatFormat.bfloat16) :
    sigmoid (ExecComplex.conj z) = ExecComplex.conj (sigmoid z) :=
  sigmoid_conj (by decide) z rfl

/-! ## Values in the kernel -/

/-- A binary32 complex number from the words of its parts. -/
def single (re im : Nat) : ExecComplex FloatFormat.binary32 :=
  ⟨Model.ofNatBits re, Model.ofNatBits im⟩

/-- A binary64 complex number from the words of its parts. -/
def double (re im : Nat) : ExecComplex FloatFormat.binary64 :=
  ⟨Model.ofNatBits re, Model.ofNatBits im⟩

/-- `sigmoid (1 + i) = 0.78204155 + 0.20195013 i` and `sigmoid (-1 + i)`, whose imaginary
part is the same and whose real part is one minus the other. -/
example :
    sigmoid (single 0x3F800000 0x3F800000) = single 0x3F4833E0 0x3E4ECB84 ∧
      sigmoid (single 0xBF800000 0x3F800000) = single 0x3E5F307F 0x3E4ECB84 := by
  decide +kernel

/-- On the imaginary axis the real part is one half: `sigmoid i = 1 / 2 + i tan (1 / 2) / 2`,
and `sigmoid 0 = 1 / 2`. -/
example :
    sigmoid (single 0 0x3F800000) = single 0x3F000000 0x3E8BDA7B ∧
      sigmoid (single 0 0) = single 0x3F000000 0 := by
  decide +kernel

/-- `sigmoid (2 - 3 i)` in the lower half-plane, and `sigmoid (-20 + 2 i)`, of the size of
`exp (-20)`. -/
example :
    sigmoid (single 0x40000000 0xC0400000) = single 0x3F93BB1C 0xBCD08224 ∧
      sigmoid (single 0xC1A00000 0x40000000) = single 0xB06BC644 0x3100CB4E := by
  decide +kernel

/-- `sigmoid (-100 + i)` is in the subnormal range of binary32: `14` and `22` least positive
numbers. `sigmoid (100 + i)` is one, with the same imaginary part. -/
example :
    sigmoid (single 0xC2C80000 0x3F800000) = single 14 22 ∧
      sigmoid (single 0x42C80000 0x3F800000) = single 0x3F800000 22 := by
  decide +kernel

/-- At the subnormal argument `(±3 + 5 i) 2 ^ -149` the result lies next to `1 / 2 + z / 4`. A
directed rounding tells on which side of one half the real part is. -/
example :
    sigmoid (single 3 5) .up = single 0x3F000001 2 ∧
      sigmoid (single 3 5) .down = single 0x3F000000 1 ∧
      sigmoid (single 0x80000003 5) .up = single 0x3F000000 2 ∧
      sigmoid (single 0x80000003 5) .down = single 0x3EFFFFFF 1 := by
  decide +kernel

/-- In binary64, `sigmoid (1 + i)` and `sigmoid (0.5 - 0.25 i)`. -/
example :
    sigmoid (double 0x3FF0000000000000 0x3FF0000000000000) =
        double 0x3FE9067C0B3F806D 0x3FC9D97084A35EB7 ∧
      sigmoid (double 0x3FE0000000000000 0xBFD0000000000000) =
        double 0x3FE3FA0FE8DC70B1 0xBFAE35A2F4321BA0 := by
  decide +kernel

/-- In binary64, `sigmoid (-700 + i)` is of the size of `exp (-700)`, and
`sigmoid (-745 + 3 i)` is below the least positive number in both parts: the least negative
number, since `cos 3` is negative, and a zero. -/
example :
    sigmoid (double 0xC085E00000000000 0x3FF0000000000000) =
        double 0x00C2B4573EC73261 0x00CD216621C543DB ∧
      sigmoid (double 0xC087480000000000 0x4008000000000000) =
        double 0x8000000000000001 0 := by
  decide +kernel

/-- Special values: `sigmoid (+∞ + i) = 1 + 0 i`, `sigmoid (-∞ + 2 i) = -0 + 0 i` with the
signs of `cos 2` and `sin 2`, `sigmoid (0 + ∞ i) = 1 / 2 + NaN i`,
`sigmoid (NaN + 0 i) = NaN + 0 i`, `sigmoid (+∞ + ∞ i) = 1 + 0 i` and
`sigmoid (-∞ + ∞ i) = 0 + 0 i`. -/
example :
    sigmoid (single 0x7F800000 0x3F800000) = single 0x3F800000 0 ∧
      sigmoid (single 0xFF800000 0x40000000) = single 0x80000000 0 ∧
      sigmoid (single 0 0x7F800000) = single 0x3F000000 0x7FC00000 ∧
      sigmoid (single 0x7FC00000 0) = single 0x7FC00000 0 ∧
      sigmoid (single 0x7F800000 0x7F800000) = single 0x3F800000 0 ∧
      sigmoid (single 0xFF800000 0x7F800000) = single 0 0 := by
  decide +kernel

/-! ## `roundoff` on programs that call `sigmoid` -/

/-- The complex number one. -/
def one (fmt : FloatFormat) : ExecComplex fmt := ⟨Model.ofRat fmt 1, Model.ofRat fmt 0⟩

/-- One rounding of `(1 + sinh a / (cosh a + cos b)) / 2`. -/
roundoff theorem sigmoid_re :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt) =>
    Model.toReal (sigmoid z).re

example (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt) :=
  show _ → |_ - (1 + Real.sinh z.re.toReal / (Real.cosh z.re.toReal + Real.cos z.im.toReal)) /
    2| ≤ _ from sigmoid_re fmt hfmt z

/-- `sigmoid z * (1 - sigmoid z)`, the closed form of the derivative of the sigmoid
function. -/
roundoff theorem sigmoid_derivative :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt) =>
    Model.toReal (sigmoid z * (one fmt - sigmoid z)).im

/-- `sigmoid` of a computed argument: the error of the product is propagated through the real
functions of the parts. -/
roundoff theorem sigmoid_of_product :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x y : ExecComplex fmt) =>
    Model.toReal (sigmoid (x * y)).im

-- The theorems and the generated bounds rest on the three standard axioms only.
run_cmd do
  for name in [``sigmoid_eq, ``sigmoidExact_value, ``sigmoidExact_parts, ``sigmoid_conj,
      ``sigmoidRat_denotes, ``toReal_sigmoid_re, ``toReal_sigmoid_im, ``isFinite_sigmoid_re,
      ``isFinite_sigmoid_im, ``sigmoid_re, ``sigmoid_derivative, ``sigmoid_of_product] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Conformance.BinaryInterchange.ComplexSigmoid
