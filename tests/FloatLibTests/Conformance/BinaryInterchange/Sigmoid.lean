/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Exact
public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.ThroughFunction
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Sigmoid
public import FloatLib.Tactic.Roundoff

/-!
# The sigmoid function of a real argument at named formats

`Model.sigmoid` rounds Mathlib's `Real.sigmoid`, the function `1 / (1 + exp (-x))`, once, in every
direction and for every format descriptor. This module states that at named formats, evaluates
values in Lean's kernel, and shows that the function of an 8-bit format computed through
binary32 is the function itself.

* The contract of one rounding in E4M3, a format without an infinity, and the value in binary64.
* Values in binary32, with a result in the subnormal range and the three directed roundings,
  and in E4M3 and E5M2: `sigmoid (-0.0625)` in E4M3, next to the midpoint of `0.46875` and
  `0.5`, rounds to `0.5`.
* Special values: a NaN, and `±∞` in E5M2.
* In E4M3 the function computed in binary32 and rounded back passes the single-rounding check
  at every word, so it is the correctly rounded function of E4M3 at every finite argument.
* `roundoff` bounds a program that calls `sigmoid` by half an ulp, with no range condition,
  and propagates the error of a computed argument.

The kernel evaluates `sigmoid` at the listed words. The instances are single values, and the
theorems they instantiate hold for all finite arguments.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.Sigmoid

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics Model

/-! ## The theorems at named formats -/

/-- In E4M3, which has no infinity, and in every direction, `sigmoid` of a finite argument
meets the contract of one rounding of `Real.sigmoid q`. -/
example (x : Model FloatFormat.e4m3) (q : ℚ) (hq : toRat? x = some q)
    (mode : IEEERoundingMode) :
    RoundsTo FloatFormat.e4m3 mode (Real.sigmoid q) false (sigmoid x mode) :=
  sigmoid_roundsTo hq mode

/-- In binary64 and in every direction, `sigmoid` of a finite argument is finite and denotes
the grid rounding of the exact value. -/
example (x : Model FloatFormat.binary64) (hx : isFinite x = true) (mode : IEEERoundingMode) :
    isFinite (sigmoid x mode) = true ∧
      toReal (sigmoid x mode) =
        roundAt FloatFormat.binary64 (Real.sigmoid (toReal x)) mode :=
  sigmoid_finite_roundAt hx mode

/-! ## Values in the kernel -/

/-- A binary32 word. -/
def single (word : Nat) : Model FloatFormat.binary32 := Model.ofNatBits word

/-- In binary32: `sigmoid 1 = 0.7310586`, `sigmoid (-1) = 0.26894143`, `sigmoid 0 = 1 / 2`,
`sigmoid (-0.0625)`, and `sigmoid (-100)`, which is 27 least positive numbers. -/
example :
    sigmoid (single 0x3F800000) = single 0x3F3B26A8 ∧
      sigmoid (single 0xBF800000) = single 0x3E89B2B1 ∧
      sigmoid (single 0) = single 0x3F000000 ∧
      sigmoid (single 0xBD800000) = single 0x3EF800AB ∧
      sigmoid (single 0xC2C80000) = single 27 := by
  decide +kernel

/-- The directed roundings of `sigmoid 1` in binary32. -/
example :
    sigmoid (single 0x3F800000) .up = single 0x3F3B26A8 ∧
      sigmoid (single 0x3F800000) .down = single 0x3F3B26A7 ∧
      sigmoid (single 0x3F800000) .towardZero = single 0x3F3B26A7 := by
  decide +kernel

/-- In E4M3: `sigmoid 1 = 0.75`, `sigmoid (-1) = 0.28125`, `sigmoid (-0.0625) = 0.5`, just
above a midpoint, `sigmoid 8 = 1` and `sigmoid (-8) = 0`, and a NaN stays a NaN. -/
example :
    sigmoid (Model.ofNatBits 0x38 : Model FloatFormat.e4m3) = Model.ofNatBits 0x34 ∧
      sigmoid (Model.ofNatBits 0xB8 : Model FloatFormat.e4m3) = Model.ofNatBits 0x29 ∧
      sigmoid (Model.ofNatBits 0x98 : Model FloatFormat.e4m3) = Model.ofNatBits 0x30 ∧
      sigmoid (Model.ofNatBits 0x50 : Model FloatFormat.e4m3) = Model.ofNatBits 0x38 ∧
      sigmoid (Model.ofNatBits 0xD0 : Model FloatFormat.e4m3) = Model.ofNatBits 0 ∧
      sigmoid (Model.ofNatBits 0x7F : Model FloatFormat.e4m3) = Model.ofNatBits 0x7F := by
  decide +kernel

/-- In E5M2: `sigmoid 1 = 0.75`, `sigmoid (-1) = 0.25`, `sigmoid (+∞) = 1` and
`sigmoid (-∞) = 0`. -/
example :
    sigmoid (Model.ofNatBits 0x3C : Model FloatFormat.e5m2) = Model.ofNatBits 0x3A ∧
      sigmoid (Model.ofNatBits 0xBC : Model FloatFormat.e5m2) = Model.ofNatBits 0x34 ∧
      sigmoid (Model.ofNatBits 0x7C : Model FloatFormat.e5m2) = Model.ofNatBits 0x3C ∧
      sigmoid (Model.ofNatBits 0xFC : Model FloatFormat.e5m2) = Model.ofNatBits 0 := by
  decide +kernel

/-! ## Through binary32 -/

/-- In E4M3 through binary32 the single-rounding check passes at every word. -/
theorem sigmoid_failures : throughFailures FloatFormat.e4m3 FloatFormat.binary32
    (fun y => sigmoid y) = [] := by
  decide +kernel

/-- So `sigmoid` computed in binary32 and rounded to E4M3 is the correctly rounded `sigmoid`
of E4M3, at every finite argument. -/
theorem sigmoid_e4m3 {x : Model FloatFormat.e4m3} (hx : isFinite x = true) :
    through FloatFormat.e4m3 FloatFormat.binary32 (fun y => sigmoid y) x = sigmoid x := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
    (by rw [Algebraic.toRat?_isSome_eq_isFinite, hx] : (toRat? x).isSome)
  have hwide := isFinite_cast_of_extends (dst := FloatFormat.binary32) (by decide) (by decide)
    .nearest hx
  obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp
    (by rw [Algebraic.toRat?_isSome_eq_isFinite, hwide] :
      (toRat? (cast FloatFormat.e4m3 FloatFormat.binary32 x)).isSome)
  have hsame : q' = q := by
    have hreal : (q' : ℝ) = q := by
      rw [← Algebraic.toReal_of_toRat?_eq_some hq',
        cast_exact_of_extends (by decide) (by decide) .nearest hx,
        Algebraic.toReal_of_toRat?_eq_some hq]
    exact Rat.cast_injective hreal
  have hcontract := sigmoid_roundsTo hq' .nearest
  rw [hsame] at hcontract
  exact (through_roundsTo (f := fun y => sigmoid y) (by decide) (by decide) hcontract
    (sigmoid_finite_roundAt hwide).1
    (by rw [sigmoid_failures]; exact List.not_mem_nil)).unique (sigmoid_roundsTo hq .nearest)

/-! ## `roundoff` -/

/-- One rounding of `1 / (1 + exp (-x))`, with the finiteness of the argument as the only
condition: the result is between zero and one. -/
roundoff theorem sigmoid_bound :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x : Model fmt) =>
    Model.toReal (sigmoid x)

example (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x : Model fmt) :=
  show isFinite x = true → |_ - 1 / (1 + Real.exp (-x.toReal))| ≤
    0 + Model.halfUlpAt fmt (1 / (1 + Real.exp (-x.toReal))) + 0 from sigmoid_bound fmt hfmt x

/-- The sigmoid function of a computed product: the error of the product is propagated through
the exponential and the quotient. -/
roundoff theorem sigmoid_of_product :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x y : Model fmt) =>
    Model.toReal (sigmoid (Model.mul x y))

/-- The same in the mixed form. -/
roundoff mixed theorem sigmoid_mixed :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x : Model fmt) =>
    Model.toReal (sigmoid x)

-- The theorems and the generated bounds rest on the three standard axioms only.
run_cmd do
  for name in [``sigmoid_eq_roundReal, ``sigmoid_roundsTo, ``sigmoid_finite_roundAt,
      ``toReal_sigmoid, ``isFinite_sigmoid, ``sigmoid_failures, ``sigmoid_e4m3,
      ``sigmoid_bound, ``sigmoid_of_product, ``sigmoid_mixed] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Conformance.BinaryInterchange.Sigmoid
