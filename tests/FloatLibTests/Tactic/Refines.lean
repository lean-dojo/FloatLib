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
public meta import Lean.Elab.Command

/-!
# Contracts, profiles and `decide_refines`

The examples compare IEEE 754 arithmetic with flush-to-zero arithmetic and with relaxed versions of
itself in binary formats, prove each verdict with `decide_refines`, refute a relaxation and a
profile with a missing operation, carry an implementation along refinement, and refute an
implementation from one observed output: the binary64 sum of two largest subnormals that a CPU
reading subnormal operands as zero (DAZ) returns as `0`, and the binary32 product just below the
smallest normal value that x86 and PTX flush to `0`. A 4-bit format given only by its values (E2M1)
gets the same comparisons, and an E2M1 multiplier that computes in binary32 is proved correctly
rounded at all 256 inputs.

Tables of the words of binary formats round every tie and every value past the largest one as
`Model.arithmetic` does, in every direction and overflow rule: E5M2 and E2M1 in the layout of
`Table.symmetric`, the formats `ieee 3 2` and `finiteMaxNaN 2 2` in code order, and E4M3 in code
order at the values where it overflows. `Table.symmetric` lists one NaN, with a clear sign bit, so
in a format without infinities a negative overflow gives that NaN where the binary model gives the
NaN of the sign. Tables in code order of `ieee 2 2` (with signaling NaNs), `ieee 3 2`, E4M3FNUZ (one
zero) and E2M1 step as `Model.arithmetic` does at every word. Within no steps a word is only itself:
IEEE 754 forbids `-0` for `1 - 1` in binary32, and an implementation that returns it there is
refuted from that output, as is an E2M1 multiplier that returns `+0` for `-1/2 * 1/2`; the sign of
that zero alone refutes rounding down against rounding to nearest; and the E2M1 multiplier through
binary32 is proved correctly rounded with the signs of its zero results. From one step on, steps
count the two zeros as one word: around a zero result a contract with steps allows both zeros, the
same words are within steps of either zero on both sides of the relation, and one to three steps
from a zero reach the same words below it as above it, in E5M2, E4M3, E4M3FNUZ and E2M1 and in
tables of E2M1, `ieee 2 2` and its layout with one zero. In a table with two words of `1` below `2`,
both step to the word of `2`, so each is one step from it and no number of steps from the other: a
distance in steps need not add up. Where the second contract allows no steps around a zero result,
the report names that zero, in binary32 and in E2M1, and the one zero of E4M3FNUZ; with steps
around a zero result it names both zeros. The searches of `decide_refines` and
`#refines` refute a stochastic first profile in a table and in binary32, a first profile that
promises nothing at a word the steps do not reach, and one whose rounding is undefined; the tactic
and the command take goals and formats written through definitions and tactic-proved fields;
`decide_refines` proves that a noncomputable implementation meets a profile; and both settle
comparisons of the 256 words of E4M3 within a hundredth of the default heartbeat budget, searching
each operation once for the report and the verdict.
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
---
info: The first does not refine the second (proved by `Profile.not_refines_of_counterexample?`).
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

/-- The contract of `P` for the operation `op`, and no promise for the others. -/
def only (op : Op) (P : Profile) : Profile := ⟨fun o => if o = op then P.contract o else none⟩

/-- Conversion from binary32 to bfloat16 with flushing is not IEEE 754 conversion: the profiles
promise the conversion only, so the counterexample is one. -/
theorem cast_flush :
    ¬ (only .cast Profile.flushToZero).Refines b32 bf16 (only .cast Profile.ieee754) := by
  decide_refines

/-- IEEE 754 arithmetic without `fma`. -/
def noFma : Profile := ⟨fun op => if op = .fma then none else Profile.ieee754.contract op⟩

/-- A profile without `fma` does not refine one with it, and IEEE 754 arithmetic refines it. -/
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

/-- An implementation that returns `-0` for `1 - 1` is not IEEE 754 in binary32, which asks for `+0`
there (IEEE 754-2019 §6.3). -/
example (run : Profile.Run b32 b32)
    (h : run .sub ![Model.posOne _, Model.posOne _] = Model.negZero _) :
    ¬ Profile.ieee754.Meets b32 b32 run :=
  Profile.not_meets_of_violates (op := .sub) rfl (by rw [h]; decide +kernel)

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

/-- The smallest normal binary32 value. -/
abbrev minNormal32 : Model .binary32 := Model.ofFields _ false 1 0
/-- `1 - 2⁻²⁴`, the binary32 value just below `1`. -/
abbrev belowOne : Model .binary32 := Model.ofFields _ false 126 (2 ^ 23 - 1)

/-- Their product `2⁻¹²⁶ (1 - 2⁻²⁴)` is tiny after rounding, and x86 with MXCSR.FZ and PTX `.ftz`
return `+0` for it. The default rule of `Profile.flushToZero` asks for the smallest normal value
there, so such an implementation does not meet that profile, while the rule
`.flushTinyAfterRounding` allows `+0`. -/
example (run : Profile.Run b32 b32) (h : run .mul ![minNormal32, belowOne] = Model.posZero _) :
    ¬ Profile.flushToZero.Meets b32 b32 run :=
  Profile.not_meets_of_violates (op := .mul) rfl (by rw [h]; decide +kernel)

/-- `+0` at that product is a result the rule `.flushTinyAfterRounding` allows. -/
example : Contract.allows? b32 b32
    { policy := { underflow := .flushTinyAfterRounding }, flushInputs := true } .mul
    ![minNormal32, belowOne] (Model.posZero _) = true := by
  decide +kernel

/-- Half a step of `1` is a probe also where it is subnormal (`1/8`, code `2`, in E3M2), `2` is one
(code `16`), and three halves and `2` are none in a format whose largest value is `1`, where the
word of three halves is a NaN. -/
example : (Model.probes FloatFormat.e3m2).map Model.toNatBits =
      [0, 1, 3, 4, 5, 12, 2, 14, 31, 16, 32, 33, 35, 36, 37, 44, 34, 46, 63, 48] ∧
    (Model.probes (FloatFormat.custom 2 1 3 .finiteMaxNaN)).all Model.isFinite := by
  decide +kernel

/-- Rounding to nearest-even is not rounding to nearest-away in binary64 division: dividing a
subnormal probe by the probe `2` gives a tie. -/
theorem div_nearest_not_away :
    ¬ (only .div Profile.ieee754).Refines b64 b64 (only .div (Profile.ieee754 .nearestAway)) := by
  decide_refines

/--
info: add: refines
sub: refines
mul: refines
div: refines
fma: refines
sqrt: refines
cast: refines
---
info: The first refines the second (proved by `Profile.refines_of_check`).
-/
#guard_msgs in
#refines Profile.ieee754, Profile.ieee754 in FloatFormat.ieee 3 3

/-- A refinement goal stated through an abbreviation. -/
abbrev selfRefines : Prop := Profile.ieee754.Refines b16 b16 Profile.ieee754
/-- A negated one. -/
abbrev upNotNearest : Prop := ¬ (Profile.ieee754 .up).Refines b16 b16 Profile.ieee754

example : selfRefines ∧ upNotNearest := ⟨by decide_refines, by decide_refines⟩

/--
error: decide_refines: `Meets` is decided by checking every input, which needs operand words that are the positions of a list, as those of a `Table` are; the words of
  b16
are not
-/
#guard_msgs in
example : Profile.ieee754.Meets b16 b16 (Profile.referenceRun b16 b16 Profile.ieee754) := by
  decide_refines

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
---
info: The first does not refine the second (proved by `Profile.not_refines_of_counterexample?`).
-/
#guard_msgs in
#refines Profile.flushToZero, Profile.ieee754 in e2m1

/-- E2M1 has signed zeros, subnormals and symmetric values, and no infinities or NaN. -/
example : e2m1.features = [("signed zeros", true), ("infinities", false), ("NaN", false),
    ("subnormals", true), ("closed under negation", true)] := by
  decide +kernel

/-- The first word with value `v` of the table `T` (E2M1 by default), with the sign bit of `v`. -/
def word (v : ℚ) (T : Table := e2m1) : T.Word :=
  (T.find? (.finite v) (decide (v < 0))).getD (T.zero false)

/-- Ties: `3/2 + 1 = 5/2` rounds to `2`, at the even place `4` (word 4), to nearest and to `3`
(word 5) away from zero, and `-1/2 * 1/2 = -1/4` rounds to `-0` (word 8), the zero of the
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

/-- The multiplier is correctly rounded at every one of the 256 pairs of E2M1 operands, the signs of
its zero results included. -/
theorem mulThrough32_correct :
    (only .mul Profile.ieee754).Meets e2m1.arithmetic e2m1.arithmetic mulThrough32 := by
  decide_refines

/-- Around a zero result no steps allow the zero of its sign alone, and one step both zeros and both
values of least magnitude: `-1/2 * 1/2 = -1/4` rounds to `-0` (word 8), and one step allows `±0`
and `±1/2` (words 0, 1, 8 and 9). In binary32 `1 - 1` rounds to `+0`: IEEE 754 forbids `-0` there
(§6.3), and one step allows it and the negative least subnormal. -/
example :
    (e2m1.all.filter (Contract.allows? e2m1 e2m1 {} .mul
      ![word (-1 / 2), word (1 / 2)])).map (·.val) = [8] ∧
    (e2m1.all.filter (Contract.allows? e2m1 e2m1 { steps := 1 } .mul
      ![word (-1 / 2), word (1 / 2)])).map (·.val) = [0, 1, 8, 9] ∧
    Contract.allows? b32 b32 {} .sub ![Model.posOne _, Model.posOne _] (Model.negZero _) = false ∧
    Contract.allows? b32 b32 { steps := 1 } .sub ![Model.posOne _, Model.posOne _]
      (Model.negZero _) = true ∧
    Contract.allows? b32 b32 { steps := 1 } .sub ![Model.posOne _, Model.posOne _]
      (Model.negMinSubnormal _) = true := by
  decide +kernel

/-- An E2M1 multiplier that returns `+0` for `-1/2 * 1/2`, which rounds to `-0`, is not correctly
rounded. -/
example (run : Profile.Run e2m1.arithmetic e2m1.arithmetic)
    (h : run .mul ![word (-1 / 2), word (1 / 2)] = e2m1.zero false) :
    ¬ (only .mul Profile.ieee754).Meets e2m1.arithmetic e2m1.arithmetic run :=
  Profile.not_meets_of_violates (op := .mul) rfl (by rw [h]; decide +kernel)

/-- A tie between `2` and `3` rounds to `3`, at the even place `4`, for both signs, also when the
list puts an infinity between the two signs. -/
example :
    let T := Table.symmetric [1 / 2, 1, 2, 3, 4] (infinities := true)
    (Contract.reference T T {} .add ![word 2 T, word (1 / 2) T] 0).map T.value = some (.finite 3) ∧
    (Contract.reference T T {} .add ![word (-2) T, word (-1 / 2) T] 0).map T.value =
      some (.finite (-3)) := by
  decide +kernel

/-- NaR and reserved words are no overflow result: past `1`, a format whose other word is NaR
overflows to `1`, and one with a reserved word and a NaN to the NaN. No NaN is listed for the
first. -/
example :
    let nar : Table :=
      { words := [(.finite 0, false), (.finite 1, false), (.exceptional .notAReal, false)] }
    let reserved : Table := { words := [(.finite 0, false), (.finite 1, false),
      (.exceptional (.reserved), false), (.exceptional (.nan), false)] }
    ((nar.round {} 0 (.rat 2)).map (·.val), (reserved.round {} 0 (.rat 2)).map (·.val),
      nar.features.lookup "NaN") = (some 1, some 3, some false) := by
  decide +kernel

/-! ## Tables of binary formats -/

/-- The words of a binary format with their values and sign bits, in code order. -/
def codeOrder (fmt : FloatFormat) : Table where
  words := (.finite 0, false) :: (List.range (2 ^ fmt.bitWidth - 1)).map fun n =>
    let w : Model fmt := Model.ofNatBits (n + 1)
    ((Model.arithmetic fmt).value w, (Model.arithmetic fmt).signBit w)
  nonempty := by simp
  zero_mem := by simp
  minNormal := ((Model.arithmetic fmt).value (Model.ofFields fmt false 1 0)).finite?

/-- The positive finite values of a binary format, in increasing order. -/
def positives (fmt : FloatFormat) : List ℚ :=
  (List.range (2 ^ (fmt.bitWidth - 1))).filterMap fun n =>
    match (Model.arithmetic fmt).value (Model.ofNatBits n : Model fmt) with
    | .finite q => if 0 < q then some q else none
    | _ => none

/-- A binary format in the layout of `Table.symmetric`, with its infinities and one NaN. -/
def symmetricOf (fmt : FloatFormat) : Table :=
  Table.symmetric (positives fmt) fmt.supportsInfinity fmt.supportsNaN (codeOrder fmt).minNormal

/-- Where roundings differ in a format with the positive values `v`: the midpoints of adjacent
values, and a quarter, half, three quarters, one and two gaps past the largest, of both signs. -/
def ties (v : List ℚ) : List ℚ :=
  let v := 0 :: v
  let top := v.getLast?.getD 0
  let gap := top - v.dropLast.getLast?.getD 0
  ((v.zip v.tail).map (fun (p : ℚ × ℚ) => (p.1 + p.2) / 2) ++ [1 / 4, 1 / 2, 3 / 4, 1, 2].map
    (top + gap * ·)).flatMap fun q => [q, -q]

/-- What a result is: the value and sign bit of a word, with every NaN of one sign alike. -/
def outcome (A : Arithmetic) (w : A.Word) : NumericalValue ℚ × Bool :=
  match A.value w with
  | .exceptional (.nan _ negative _) => (.exceptional (.nan none negative), negative)
  | v => (v, A.signBit w)

/-- The results of rounding `q` under `p`, at the entropies `A` gives for it, which reach every
outcome (`Arithmetic.round_mem`). -/
def outcomes (A : Arithmetic) (p : QuantizationPolicy) (q : ℚ) : List (NumericalValue ℚ × Bool) :=
  (A.entropies (.rat q)).filterMap fun e => (A.round p e (.rat q)).map (outcome A)

/-- Whether the table `T` rounds every value of `qs` as `Model.arithmetic fmt` does, in every
direction and overflow rule, with gradual underflow: to the same results, and for stochastic
rounding to the same two outcomes. -/
def agrees (fmt : FloatFormat) (T : Table) (qs : List ℚ) : Bool :=
  [RoundingMode.nearest, .nearestAway, .towardZero, .up, .down, .away, .stochastic].all fun r =>
    [OverflowMode.native, .saturate].all fun o => qs.all fun q =>
      let p : QuantizationPolicy := { rounding := r, overflow := o }
      let m := outcomes fmt p q
      let t := outcomes T p q
      m.all t.contains && t.all m.contains

-- Ties and values past the largest one, of both signs, round as in the binary model: all of them
-- in E5M2 and E2M1 (the layout of `Table.symmetric`) and in `ieee 3 2` and `finiteMaxNaN 2 2`
-- (code order), whose last values are at an odd and an even place, and the values where E4M3
-- overflows (code order).
#guard agrees .e5m2 (symmetricOf .e5m2) (ties (positives .e5m2))
#guard agrees (.ieee 3 2) (codeOrder (.ieee 3 2)) (ties (positives (.ieee 3 2)))
#guard agrees (.finiteMaxNaN 2 2) (codeOrder (.finiteMaxNaN 2 2))
  (ties (positives (.finiteMaxNaN 2 2)))
#guard agrees .e4m3 (codeOrder .e4m3) [464, -464, 465, -465, 470, 480, -480]
#guard agrees .e2m1 e2m1 (ties (positives .e2m1))

/-- In the table of the format with two exponent and two fraction bits and a NaN at the all-ones
word, `6 + 1/2` rounds to the largest value `6`, whose significand is even, as OCP OFP8 E4M3 rounds
`464` to `448`. -/
example : Contract.Allows (codeOrder (.finiteMaxNaN 2 2)) (codeOrder (.finiteMaxNaN 2 2)) {} .add
    ![word 6 (codeOrder (.finiteMaxNaN 2 2)), word (1 / 2) (codeOrder (.finiteMaxNaN 2 2))]
    (word 6 (codeOrder (.finiteMaxNaN 2 2))) :=
  Contract.allows?_iff.mp (by decide +kernel)

/-- Whether the table of the words of `fmt` in code order steps as `Model.arithmetic fmt` does, at
every word. -/
def sameSteps (fmt : FloatFormat) : Bool :=
  let T := codeOrder fmt
  (List.finRange T.words.length).all fun t =>
    let w : Model fmt := Model.ofNatBits t.val
    ((Model.arithmetic fmt).next w : Model fmt).toNatBits == (T.next t).val &&
      ((Model.arithmetic fmt).prev w : Model fmt).toNatBits == (T.prev t).val

-- With signaling NaNs (`ieee 2 2`), with one zero (E4M3FNUZ), and without infinities or NaN.
#guard sameSteps (.ieee 2 2) && sameSteps (.ieee 3 2) && sameSteps .e4m3fnuz && sameSteps .e2m1

/-! ## Steps at zero -/

/-- In every format the two zeros are within one step of each other, and within no steps only when
the format has one zero. -/
example (A : Arithmetic) : A.Within 1 (A.zero true) (A.zero false) ∧
    (A.Within 0 (A.zero true) (A.zero false) ↔ A.zero true = A.zero false) :=
  ⟨(Arithmetic.within_zero_iff one_pos true false).mpr (Arithmetic.Within.refl 1 _),
    Arithmetic.within_zero_steps⟩

/-- A table with the value `0`, two words of the value `1` and the value `2`. -/
def twoOnes : Table where
  words := [(.finite 0, false), (.finite 1, false), (.finite 1, false), (.finite 2, false)]

/-- The word of `twoOnes` at a position, as a word of its arithmetic. -/
def twoOnesAt (i : Fin 4) : twoOnes.arithmetic.Word := ⟨i, i.isLt⟩

/-- A distance in steps need not add up (`Refines.trans_of`): in `twoOnes` both words of `1` step to
the word of `2`, so each is one step from it, but no number of steps from the other. The two zeros
of E2M1 step to one word too, and are one step apart. -/
example (k : ℕ) :
    twoOnes.arithmetic.next (twoOnesAt 1) = twoOnesAt 3 ∧
      twoOnes.arithmetic.next (twoOnesAt 2) = twoOnesAt 3 ∧
      twoOnes.arithmetic.Within 1 (twoOnesAt 1) (twoOnesAt 3) ∧
      twoOnes.arithmetic.Within 1 (twoOnesAt 3) (twoOnesAt 2) ∧
      ¬ twoOnes.arithmetic.Within k (twoOnesAt 1) (twoOnesAt 2) ∧
      e2m1.arithmetic.next (e2m1.zero true) = e2m1.arithmetic.next (e2m1.zero false) ∧
      e2m1.arithmetic.Within 1 (e2m1.zero true) (e2m1.zero false) := by
  -- From every word but the zero, one step and so every positive number of steps reach the word
  -- of `2`.
  have hstep : ∀ i : Fin 4, i ≠ 0 → twoOnes.arithmetic.step (twoOnesAt i) = twoOnesAt 3 := by
    decide +kernel
  have hiter (i : Fin 4) (hi : i ≠ 0) (j : ℕ) :
      twoOnes.arithmetic.step^[j + 1] (twoOnesAt i) = twoOnesAt 3 := by
    induction j with
    | zero => exact hstep i hi
    | succ j ih => rw [Function.iterate_succ_apply', ih]; exact hstep 3 (by decide)
  refine ⟨by decide +kernel, by decide +kernel, Arithmetic.within?_iff.mp (by decide +kernel),
    Arithmetic.within?_iff.mp (by decide +kernel), ?_, by decide +kernel,
    Arithmetic.within?_iff.mp (by decide +kernel)⟩
  -- With no step the two words of `1` differ, and one step or more lands on the word of `2`.
  rintro (h | ⟨-, _ | j, -, h | h⟩)
  all_goals first
    | exact absurd h (by decide +kernel)
    | rw [hiter _ (by decide) j] at h; exact absurd h (by decide +kernel)

/-- From one step on, the same words are within `k` steps of either zero as the second word, where
`Contract.Allows` puts the reference result. -/
example (A : Arithmetic) (k : ℕ) (hk : 0 < k) (r : A.Word) :
    A.Within k r (A.zero true) ↔ A.Within k r (A.zero false) :=
  ⟨fun h => ((Arithmetic.within_zero_iff hk true false).mp h.symm).symm,
    fun h => ((Arithmetic.within_zero_iff hk false true).mp h.symm).symm⟩

/-- In binary32 that is `Model.WithinSteps`, whose bounds in ulps then apply: `-0` is within one
step of `+0`, and not within no steps. -/
example : Model.WithinSteps 1 (Model.negZero .binary32) (Model.posZero _) ∧
    ¬ Model.WithinSteps 0 (Model.negZero .binary32) (Model.posZero _) :=
  ⟨Model.arithmetic_within_iff.mp
      ((Arithmetic.within_zero_iff one_pos true false).mpr (Arithmetic.Within.refl 1 _)),
    fun h => absurd (Arithmetic.within_zero_steps.mp (Model.arithmetic_within_iff.mpr h))
      (show ¬ Model.negZero .binary32 = Model.posZero _ by decide +kernel)⟩

/-- The two least subnormals of binary32 are two steps apart, through the zeros, and not one. -/
example : b32.within? 1 (Model.negMinSubnormal _) (Model.posMinSubnormal _) = false ∧
    b32.within? 2 (Model.negMinSubnormal _) (Model.posMinSubnormal _) = true := by
  decide +kernel

/-- The sign of a zero result alone refutes rounding down against rounding to nearest: `1 - 1` is
`-0` rounded down and `+0` to nearest (IEEE 754-2019 §6.3), so `-0` (the word `0x80000000`) is a
counterexample there. -/
example : (Profile.counterexample? b32 b32 (only .sub (Profile.ieee754 .down))
      (only .sub Profile.ieee754) .sub ![Model.posOne _, Model.posOne _]).map Model.toNatBits =
      some 0x80000000 ∧
    ¬ (only .sub (Profile.ieee754 .down)).Refines b32 b32 (only .sub Profile.ieee754) :=
  ⟨by decide +kernel, Profile.not_refines_of_counterexample? (op := .sub)
    (x := ![Model.posOne _, Model.posOne _]) (by decide +kernel)⟩

/-- The words of a binary format, in code order. -/
def words (fmt : FloatFormat) : List (Model fmt) :=
  (List.range (2 ^ fmt.bitWidth)).map Model.ofNatBits

/-- The word of `T` with the negated value and the other sign bit, for a finite word that has one;
every other word itself. -/
def tableNeg (T : Table) (w : T.Word) : T.Word :=
  match T.value w with
  | .finite q => (T.find? (.finite (-q)) !(T.signBit w)).getD w
  | _ => w

/-- Whether `k` steps from either zero of `A` reach the same words of `ws`, and reach a word exactly
when they reach its negation `neg`. -/
def mirrored (A : Arithmetic) (ws : List A.Word) (neg : A.Word → A.Word) (k : ℕ) : Bool :=
  ws.all fun w => A.within? k (A.zero true) w == A.within? k (A.zero false) w &&
    A.within? k (A.zero false) w == A.within? k (A.zero false) (neg w)

-- From one step to three, in E5M2, E4M3, E4M3FNUZ (one zero) and E2M1, and in the tables of E2M1,
-- of `ieee 2 2` and of the same layout with one zero, in code order.
#guard [1, 2, 3].all fun k =>
  [FloatFormat.e5m2, .e4m3, .e4m3fnuz, .e2m1].all fun fmt =>
    mirrored (Model.arithmetic fmt) (words fmt) Model.neg k
#guard [1, 2, 3].all fun k =>
  mirrored e2m1 e2m1.all (tableNeg e2m1) k &&
    [codeOrder (.ieee 2 2), codeOrder (.finiteUnsignedZero 2 2)].all fun T =>
      mirrored T T.all (tableNeg T) k

/-- Rounding up within one step allows no result at `1/2 * 1/2` that rounding toward zero within two
forbids, in E2M1 and at the least subnormal times one half in binary32: the first allows the value
of least magnitude and the words one step from it, `±0` and the next value, which are within two
steps of `+0`, the result of the second. -/
example :
    Profile.counterexample? e2m1 e2m1 (only .mul ((Profile.ieee754 .up).relax 1))
      (only .mul ((Profile.ieee754 .towardZero).relax 2)) .mul ![word (1 / 2), word (1 / 2)] =
      none ∧
    Profile.counterexample? b32 b32 (only .mul ((Profile.ieee754 .up).relax 1))
      (only .mul ((Profile.ieee754 .towardZero).relax 2)) .mul
      ![Model.posMinSubnormal _, Model.ofFields _ false 126 0] = none := by
  decide +kernel

-- Where the second contract allows no steps around a zero result, the report names that zero: `+0`
-- in binary32, `-0` in E2M1 (the conversion of its ninth probe, `-0`), and the one zero of
-- E4M3FNUZ. With steps around a zero result it names both zeros, since the same words lie within
-- the steps of either, in E2M1 and in binary32.
/--
info: add: does not refine
  steps: 1 vs 0
  at (0, 0) the first allows 1e-45; the second allows only 0
sub: does not refine
  steps: 1 vs 0
  at (0, 0) the first allows 1e-45; the second allows only 0
mul: does not refine
  steps: 1 vs 0
  at (0, 0) the first allows 1e-45; the second allows only 0
div: does not refine
  steps: 1 vs 0
  at (0, 1e-45) the first allows 1e-45; the second allows only 0
fma: does not refine
  steps: 1 vs 0
  at (0, 0, 0) the first allows 1e-45; the second allows only 0
sqrt: does not refine
  steps: 1 vs 0
  at (0) the first allows 1e-45; the second allows only 0
cast: does not refine
  steps: 1 vs 0
  at (0) the first allows 1e-45; the second allows only 0
---
info: The first does not refine the second (proved by `Profile.not_refines_of_counterexample?`).
-/
#guard_msgs in
#refines Profile.ieee754.relax 1, Profile.ieee754 in FloatFormat.binary32

#guard counterexampleText e2m1 e2m1 (only .cast (Profile.ieee754.relax 1))
    (only .cast Profile.ieee754) .cast {} 8 ==
    "at (-0) the first allows 1/2; the second allows only -0" &&
  counterexampleText (Model.arithmetic .e4m3fnuz) (Model.arithmetic .e4m3fnuz)
    (only .mul (Profile.ieee754.relax 1)) (only .mul Profile.ieee754) .mul {} 0 ==
    "at (0, 0) the first allows 0.001; the second allows only 0" &&
  counterexampleText e2m1 e2m1 (only .cast (Profile.ieee754.relax 2))
    (only .cast (Profile.ieee754.relax 1)) .cast { steps := 1 } 8 ==
    "at (-0) the first allows 1; the second allows only results within 1 steps of 0 or -0" &&
  counterexampleText b32 b32 (only .mul (Profile.ieee754.relax 2))
    (only .mul (Profile.ieee754.relax 1)) .mul { steps := 1 } 0 ==
    "at (0, 0) the first allows 3e-45; the second allows only results within 1 steps of 0 or -0"

/-! ## Searches the probes did not settle -/

/-- A table with the values `0`, `±1` and `±2`. -/
def small : Table := Table.symmetric [1, 2]

/-- Stochastic division is not rounding down: at `(1, 2)` entropy `1` gives `1`, which rounding
down forbids. -/
theorem stochastic_not_down :
    ¬ (only .div (Profile.ieee754 .stochastic)).Refines small small
      (only .div (Profile.ieee754 .down)) := by
  decide_refines

-- The search builds the tuple at each position alone, in the order of `tuples`: here every triple
-- of five values.
#guard (List.range (5 ^ 3)).all fun i =>
  (List.finRange 3).map (tupleAt 5 ((List.range 5).getD · 0) 3 i) ==
    (List.finRange 3).map ((tuples (List.range 5) 3).getD i fun _ => 0)

-- What a stochastic contract allows is each of its outcomes: at `(1, 2)` division gives `0` or `1`.
#guard operandsText small .div 8 == "(1, 2)" &&
  allowedText small small { policy := { rounding := .stochastic } } .div 8 == "only 0 or 1" &&
  allowedText small small { policy := { rounding := .stochastic }, steps := 1 } .div 8 ==
    "only results within 1 steps of 0 or -0 or 1"

/-- A first profile that promises nothing allows every word, also one the steps of the second do
not reach: in `[0, 1, 1]` the second `1` is no step from anything, and a conversion within one step
of `0` cannot be it. -/
theorem nothing_not_cast :
    ¬ (⟨fun _ => none⟩ : Profile).Refines
      ({ words := [(.finite 0, false), (.finite 1, false), (.finite 1, false)] } : Table)
      ({ words := [(.finite 0, false), (.finite 1, false), (.finite 1, false)] } : Table)
      (only .cast (Profile.ieee754.relax 1)) := by
  decide_refines

/-- A first profile whose rounding is undefined allows every result: a table has no rounding under
`.flushTinyAfterRounding`. -/
theorem tiny_not_ieee754 :
    ¬ (Profile.flushToZero .nearest .flushTinyAfterRounding false).Refines e2m1 e2m1
      Profile.ieee754 := by
  decide_refines

/-- Stochastic multiplication is not rounding away in binary32: the search reads both outcomes of
the first, at the entropies the format gives, and the lower outcome of the least subnormal squared,
`+0`, is one that rounding away forbids. -/
theorem stochastic_mul_not_away :
    ¬ (only .mul (Profile.ieee754 .stochastic)).Refines b32 b32
      (only .mul (Profile.ieee754 .away)) := by
  decide_refines

/-- Rounding toward zero gives one of the two outcomes of stochastic rounding at every input, so
its reference implementation meets stochastic multiplication in E2M1. -/
theorem towardZero_meets_stochastic :
    (only .mul (Profile.ieee754 .stochastic)).Meets e2m1 e2m1
      (Profile.referenceRun e2m1 e2m1 (Profile.ieee754 .towardZero)) := by
  decide_refines

/-- The reference implementation of correctly rounded multiplication, as a definition that is not
compiled code. -/
noncomputable def mulReference : Profile.Run e2m1 e2m1 :=
  Profile.referenceRun e2m1 e2m1 (only .mul Profile.ieee754)

/-- `decide_refines` cannot evaluate `mulReference`, so the kernel alone checks every input. -/
example : (only .mul Profile.ieee754).Meets e2m1 e2m1 mulReference := by
  decide_refines

/--
error: decide_refines: `Profile.meets?` is false: at some input the implementation returns a result that `Contract.allows?` does not accept
-/
#guard_msgs in
example : (only .mul Profile.ieee754).Meets e2m1 e2m1
    (Profile.referenceRun e2m1 e2m1 (Profile.ieee754 .up)) := by
  decide_refines

/-! ## Heartbeats

Comparing operations of 256 words given by their values (E4M3) runs thousands of roundings. A
hundredth of the default budget is enough: the search runs as compiled code, which checks no
heartbeats, and the proof of the verdict that follows it starts with the budget afresh. -/

open Lean Elab Command in
/-- The heartbeats, in thousands, that elaborating `cmd` uses. -/
meta def heartbeatsOf (cmd : TSyntax `command) : CommandElabM ℕ := do
  let start ← IO.getNumHeartbeats
  elabCommand cmd
  return ((← IO.getNumHeartbeats) - start) / 1000

-- Addition with subnormal operands read as zero, which the sampled probes of the 256 words do not
-- refute, so that neither the check nor the search settles it. `#refines` and `decide_refines`
-- search it once for the report and the verdict: each uses less than one and a half times the
-- heartbeats of the search alone, and a hundredth of the default budget for each step after it.
/--
info: none
---
info: add: not settled by the check or the probes
  subnormal operands: read as zero vs kept
sub: the second promises nothing
mul: the second promises nothing
div: the second promises nothing
fma: the second promises nothing
sqrt: the second promises nothing
cast: the second promises nothing
---
info: Not settled: the check fails and the search found no counterexample at the probe inputs.
---
error: decide_refines: the search found no counterexample at the probe inputs
add: not settled by the check or the probes
  subnormal operands: read as zero vs kept
sub: the second promises nothing
mul: the second promises nothing
div: the second promises nothing
fma: the second promises nothing
sqrt: the second promises nothing
cast: the second promises nothing
-/
#guard_msgs in
open Lean Elab Command in
run_cmd do
  let search ← heartbeatsOf (← `(command| #eval Profile.refutingProbe? (codeOrder .e4m3)
    (codeOrder .e4m3) (only .add (Profile.flushToZero .nearest .gradual))
    (only .add Profile.ieee754) .add))
  let command ← heartbeatsOf (← `(command| set_option maxHeartbeats 2000 in
    #refines only .add (Profile.flushToZero .nearest .gradual), only .add Profile.ieee754 in
      codeOrder .e4m3))
  let tactic ← heartbeatsOf (← `(command| set_option maxHeartbeats 2000 in
    example : ¬ (only .add (Profile.flushToZero .nearest .gradual)).Refines (codeOrder .e4m3)
      (codeOrder .e4m3) (only .add Profile.ieee754) := by decide_refines))
  unless 2 * command < 3 * search && 2 * tactic < 3 * search do
    throwError "the search alone used {search} thousand heartbeats, #refines {command} thousand \
      and decide_refines {tactic} thousand"

/-- Addition with subnormal operands read as zero, which the sampled probes of the 256 words do not
refute, and multiplication rounded in the direction `rounding`, which they refute when it is not
to nearest. -/
def dazAddMul (rounding : RoundingMode) : Profile := ⟨fun op =>
  if op = .add then (Profile.flushToZero .nearest .gradual).contract op
  else if op = .mul then (Profile.ieee754 rounding).contract op else none⟩

/-- IEEE 754 addition and multiplication. -/
def ieeeAddMul : Profile :=
  ⟨fun op => if op = .add ∨ op = .mul then Profile.ieee754.contract op else none⟩

/--
info: add: not settled by the check or the probes
  subnormal operands: read as zero vs kept
sub: the second promises nothing
mul: does not refine
  rounding: up vs nearest
  at (1/64, 1/64) the first allows 1/512; the second allows only 0
div: the second promises nothing
fma: the second promises nothing
sqrt: the second promises nothing
cast: the second promises nothing
---
info: The first does not refine the second (proved by `Profile.not_refines_of_counterexample?`).
-/
#guard_msgs in
set_option maxHeartbeats 2000 in
-- A hundredth of the default budget, enough for each step after the search.
#refines dazAddMul .up, ieeeAddMul in codeOrder .e4m3

set_option maxHeartbeats 2000 in
-- A hundredth of the default budget, enough for each step after the search.
example : ¬ (dazAddMul .down).Refines (codeOrder .e4m3) (codeOrder .e4m3) ieeeAddMul := by
  decide_refines

end FloatLibTests.Tactic.Refines
