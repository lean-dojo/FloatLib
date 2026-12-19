/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Tactic.Refines
public import FloatLib.Floats.Formats.BinaryInterchange.Contract
public meta import FloatLib.Floats.Formats.BinaryInterchange.Contract
public import FloatLibTests.Fixtures.E2M1
public meta import FloatLibTests.Fixtures.E2M1
public import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog

/-!
# Contracts, profiles and `decide_refines`

The examples compare IEEE 754 arithmetic with flush-to-zero arithmetic and with relaxed versions of
itself in binary formats, prove each verdict with `decide_refines`, refute a relaxation and a
profile with a missing operation, carry an implementation along refinement, and refute an
implementation from one observed output: the binary64 sum of two largest subnormals that a
flush-to-zero CPU returns as `0`. A 4-bit format given only by its values (E2M1) gets the same
comparisons, and an E2M1 multiplier that computes in binary32 is proved correctly rounded at all
256 inputs.
-/

@[expose] public section

namespace FloatLibTests.Tactic.Refines

open FloatLib.Numerics FloatLib.Numerics.Refine
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLibTests.Fixtures (e2m1)

/-- binary16. -/
abbrev b16 : Arithmetic := Model.arithmetic .binary16
/-- bfloat16. -/
abbrev bf16 : Arithmetic := Model.arithmetic .bfloat16
/-- binary32. -/
abbrev b32 : Arithmetic := Model.arithmetic .binary32
/-- binary64. -/
abbrev b64 : Arithmetic := Model.arithmetic .binary64
/-- E4M3. -/
abbrev e4m3 : Arithmetic := Model.arithmetic .e4m3

/-- The largest subnormal of binary64. -/
abbrev maxSubnormal : Model .binary64 := Model.ofFields _ false 0 (2 ^ 52 - 1)

/--
info: add: does not refine
  underflow: flushToZero vs gradual
  subnormal operands: read as zero vs kept
  at (0, 1e-45) the first allows 0; the second allows only 1e-45
sub: does not refine
  underflow: flushToZero vs gradual
  subnormal operands: read as zero vs kept
  at (0, 1e-45) the first allows 0; the second allows only -1e-45
mul: does not refine
  underflow: flushToZero vs gradual
  subnormal operands: read as zero vs kept
  at (1e-45, 1) the first allows 0; the second allows only 1e-45
div: does not refine
  underflow: flushToZero vs gradual
  subnormal operands: read as zero vs kept
  at (1e-45, 1.1754944e-38) the first allows 0; the second allows only 1.1920929e-7
fma: does not refine
  underflow: flushToZero vs gradual
  subnormal operands: read as zero vs kept
  at (0, 0, 1e-45) the first allows 0; the second allows only 1e-45
sqrt: does not refine
  underflow: flushToZero vs gradual
  subnormal operands: read as zero vs kept
  at (1e-45) the first allows 0; the second allows only 3.743392e-23
cast: does not refine
  underflow: flushToZero vs gradual
  subnormal operands: read as zero vs kept
  at (1e-45) the first allows 0; the second allows only 1e-45
The first does not refine the second (proved by `Profile.not_refines_of_counterexample?`).
-/
#guard_msgs in
#refines Profile.flushToZero, Profile.ieee754 in FloatFormat.binary32

/-- Flush-to-zero arithmetic is not IEEE 754 arithmetic in binary64. -/
theorem flushToZero_not_ieee754 : ¬ Profile.flushToZero.Refines b64 b64 Profile.ieee754 := by
  decide_refines

/-- IEEE 754 arithmetic is within two steps of itself in E4M3. -/
theorem ieee754_relax : Profile.ieee754.Refines e4m3 e4m3 (Profile.ieee754.relax 2) := by
  decide_refines

/-- Rounding upward is not rounding to nearest, even with gradual underflow on both sides. -/
theorem up_not_nearest : ¬ (Profile.ieee754 .up).Refines b16 b16 Profile.ieee754 := by
  decide_refines

/-- One more step is a weaker promise: `+0 + +0` may then be the least subnormal. -/
theorem relax_not_ieee754 : ¬ (Profile.ieee754.relax 1).Refines b32 b32 Profile.ieee754 := by
  decide_refines

/-- Conversion from binary32 to bfloat16 with flushing is not IEEE 754 conversion. -/
theorem cast_flush : ¬ Profile.flushToZero.Refines b32 bf16 Profile.ieee754 := by
  decide_refines

/-- IEEE 754 arithmetic without `fma`. -/
def noFma : Profile := ⟨fun op => if op = .fma then none else Profile.ieee754.contract op⟩

/-- A profile without `fma` does not refine one with it, and every profile refines it. -/
example : ¬ noFma.Refines bf16 bf16 Profile.ieee754 ∧ Profile.ieee754.Refines bf16 bf16 noFma :=
  ⟨by decide_refines, by decide_refines⟩

/-- The reference implementation of IEEE 754 meets every relaxation of it. -/
example : (Profile.ieee754.relax 1).Meets b32 b32 (Profile.referenceRun b32 b32 Profile.ieee754) :=
  (Profile.meets_referenceRun _ _ _).of_refines (by decide_refines)

/-- An implementation that returns `0` for the sum of two largest subnormals is not IEEE 754. -/
example (run : Profile.Run b64 b64)
    (h : run .add ![maxSubnormal, maxSubnormal] = Model.posZero _) :
    ¬ Profile.ieee754.Meets b64 b64 run :=
  Profile.not_meets_of_violates (op := .add) rfl (by rw [h]; decide +kernel)

/-- In a format with two exponent bits and one fraction bit, `√(1/2)` rounded up is `1` with gradual
underflow, and `+0` when tiny results flush after rounding: at precision two it rounds to `3/4`,
below the smallest normal value `1`. -/
example :
    let fmt : FloatFormat := .ieee 2 1
    let half : Model fmt := Model.ofFields fmt false 0 1
    (Contract.reference (Model.arithmetic fmt) (Model.arithmetic fmt)
      { policy := { rounding := .up } } .sqrt ![half] 0).map Model.toRat? = some (some 1) ∧
    (Contract.reference (Model.arithmetic fmt) (Model.arithmetic fmt)
      { policy := { rounding := .up, underflow := .flushTinyAfterRounding } } .sqrt ![half] 0).map
      Model.toRat? = some (some 0) := by
  decide +kernel

/-! ## A format given by its values -/

/--
info: add: does not refine
  underflow: flushToZero vs gradual
  subnormal operands: read as zero vs kept
  at (0, 1/2) the first allows 0; the second allows only 1/2
sub: does not refine
  underflow: flushToZero vs gradual
  subnormal operands: read as zero vs kept
  at (0, 1/2) the first allows 0; the second allows only -1/2
mul: does not refine
  underflow: flushToZero vs gradual
  subnormal operands: read as zero vs kept
  at (1/2, 1) the first allows 0; the second allows only 1/2
div: does not refine
  underflow: flushToZero vs gradual
  subnormal operands: read as zero vs kept
  at (1/2, 1) the first allows 0; the second allows only 1/2
fma: does not refine
  underflow: flushToZero vs gradual
  subnormal operands: read as zero vs kept
  at (0, 0, 1/2) the first allows 0; the second allows only 1/2
sqrt: does not refine
  underflow: flushToZero vs gradual
  subnormal operands: read as zero vs kept
  at (1/2) the first allows 0; the second allows only 1/2
cast: does not refine
  underflow: flushToZero vs gradual
  subnormal operands: read as zero vs kept
  at (1/2) the first allows 0; the second allows only 1/2
The first does not refine the second (proved by `Profile.not_refines_of_counterexample?`).
-/
#guard_msgs in
#refines Profile.flushToZero, Profile.ieee754 in e2m1

/-- E2M1 has signed zeros, subnormals and symmetric values, and no infinities or NaN. -/
example : e2m1.features = [("signed zeros", true), ("infinities", false), ("NaN", false),
    ("subnormals", true), ("closed under negation", true)] := by
  decide +kernel

/-- The first word of E2M1 with value `v` and sign bit `sign`. -/
def word (v : ℚ) (sign : Bool := decide (v < 0)) : e2m1.Word :=
  (e2m1.find? (.finite v) sign).getD (e2m1.zero false)

/-- Ties: `3/2 + 1 = 5/2` rounds to the even code `2` (position 4) to nearest and to `3`
(position 5) away from zero, and `-1/2 * 1/2 = -1/4` rounds to `-0` (position 8), the zero of the
negative product. -/
example :
    (Contract.reference e2m1.arithmetic e2m1.arithmetic {} .add ![word (3 / 2), word 1] 0).map
      (·.val) = some 4 ∧
    (Contract.reference e2m1.arithmetic e2m1.arithmetic { policy := { rounding := .nearestAway } }
      .add ![word (3 / 2), word 1] 0).map (·.val) = some 5 ∧
    (Contract.reference e2m1.arithmetic e2m1.arithmetic {} .mul ![word (-1 / 2), word (1 / 2)]
      0).map (·.val) = some 8 := by
  decide +kernel

/-- In E2M1 too, IEEE 754 arithmetic is within one step of itself, and not the other way. -/
example : Profile.ieee754.Refines e2m1.arithmetic e2m1.arithmetic (Profile.ieee754.relax 1) ∧
    ¬ (Profile.ieee754.relax 1).Refines e2m1.arithmetic e2m1.arithmetic Profile.ieee754 :=
  ⟨by decide_refines, by decide_refines⟩

/-- Correctly rounded multiplication, and no promise for the other operations. -/
def mulOnly : Profile := ⟨fun op => if op = .mul then some {} else none⟩

/-- E2M1 multiplication through binary32: each operand converted exactly, the product rounded in
binary32, and the result converted back to E2M1. -/
def mulThrough32 : Profile.Run e2m1.arithmetic e2m1.arithmetic
  | .mul, x =>
      let up (w : e2m1.Word) : Model .binary32 :=
        (Contract.reference e2m1.arithmetic b32 {} .cast ![w] 0).getD (Model.posZero _)
      let product : Model .binary32 :=
        (Contract.reference b32 b32 {} .mul ![up (x 0), up (x 1)] 0).getD (Model.posZero _)
      (Contract.reference b32 e2m1.arithmetic {} .cast ![product] 0).getD (e2m1.zero false)
  | _, _ => e2m1.zero false

/-- The multiplier is correctly rounded at every one of the 256 pairs of E2M1 operands. -/
theorem mulThrough32_correct : mulOnly.Meets e2m1.arithmetic e2m1.arithmetic mulThrough32 := by
  decide_refines

end FloatLibTests.Tactic.Refines
