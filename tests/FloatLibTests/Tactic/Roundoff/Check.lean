/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Configured
public import FloatLib.Floats.Formats.IEEE754
public import FloatLib.Tactic.Roundoff
meta import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.CorrectlyRounded.Runtime

/-!
# `#roundoff_check`: is a generated bound useful?

`#roundoff_check` evaluates the bound and the reference of a generated theorem at given or sampled
inputs and warns when the bound is at least the magnitude of the reference, where the theorem
does not fix the sign of the result. These checks read its reports: for a subtraction that
cancels and its rewritten form, for sampled inputs of a loop, for a native program, for a
reference with a logarithm that is enclosed rather than exact, for a program in a directed
rounding attribute, for an absolute bound, whose half ulps branch on real values, for inputs that
are Booleans, pairs, records and containers with a registered builder, and for a statement whose
conclusion it cannot read. The spacing of a grid at zero is read off the family of its exponent
function, and refused for a function of no family.

The enclosures keep their precision relative to the magnitude of a value, so binary64 and
binary128 values far below `2 ^ -320` are reported exactly, and an exponential of a very negative
argument has its digits. A closed theorem whose reference rounds a literal is evaluated through
the integer rounding of the literal's enclosure. A zero bound fixes the result, a statement whose
enclosures cannot decide the warning says so, and an absolute theorem whose intermediate
overflows names its failed premise. A case whose guard the evaluation does not settle is read
from the cases whose bounds hold where their premises do. The spacings of a grid over an
enclosure take the drop of abrupt underflow into account. A negative power of zero is zero, as in
Lean. An option is sampled as `none` or `some`, and as `none` where its payload has no sampled
value, and the premise of a builder is evaluated at its sampled arguments. An integer rounding, a
premise about it, a divisor and the argument of a logarithm that the first precision does not
settle are evaluated at the next one, and an error is reported only where no precision gets
through. Each bound of a conjunction has its own report, the two cases of a branch are one bound,
a ratio just below one is not printed as one, a ratio that is only enclosed is printed as its
enclosure, and a bound is rounded up.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.RoundoffCheck

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

section Configured

variable {format : FloatFormat} {plan : Configured.StoragePlan format} {code : Type}
  [ExecFloat.ModelCodec plan (Model format) code]
  [ExecFloat.Backend.PolicyFor (Configured.Family format code plan)]

local notation "Value" => ExecFloat (Configured.Family format code plan)

/-- `1 / (1 + s) - 1`, which cancels for small `s`. -/
def cancelling (s : Value) : Value := 1 / (1 + s) - 1

/-- The mixed theorem of the cancelling form. -/
roundoff mixed theorem cancelling_mixedError :=
  fun (s : Value) (hformat : format.isIEEE = true) (hs : 0 ≤ ExecFloat.Binary.toReal s) =>
    ExecFloat.Binary.toReal (cancelling s)

/-- The same value as `-(s / (1 + s))`, with no cancellation. -/
def stable (s : Value) : Value := -(s / (1 + s))

/-- The mixed theorem of the stable form. -/
roundoff mixed theorem stable_mixedError :=
  fun (s : Value) (hformat : format.isIEEE = true) (hs : 0 ≤ ExecFloat.Binary.toReal s) =>
    ExecFloat.Binary.toReal (stable s)

/-- A dot product. -/
def dot {n : Nat} (x y : Fin n → Value) : Value :=
  Fin.foldl n (fun s j => s + x j * y j) 0

/-- The mixed theorem of the dot product. -/
roundoff mixed theorem dot_mixedError :=
  fun {n : Nat} (x y : Fin n → Value) (hformat : format.isIEEE = true) =>
    ExecFloat.Binary.toReal (dot x y)

/-- The closed forward theorem of the dot product. -/
roundoff closed theorem dot_closed :=
  fun {n : Nat} (x y : Fin n → Value) (hformat : format.isIEEE = true) =>
    ExecFloat.Binary.toReal (dot x y)

end Configured

-- At `s = 2⁻²⁴` in binary32 the sum `1 + s` rounds to one and the computed value is zero: the
-- bound exceeds the reference, and the command warns.
/--
warning: evaluated at 1 input
  computed value  0
  reference       -5.9604641e-8 (exact)
  error           5.960e-8
  bound           1.193e-7 (bound / error = 2.00)
  premises        3 hold, 0 do not, 0 not evaluated
  The bound is at least the magnitude 5.960e-8 of the reference: there the theorem does not fix
  the sign of the result.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check cancelling_mixedError (5.9604645e-8 : Binary32)

-- The stable form at the same input.
/--
info: evaluated at 1 input
  computed value  -5.9604645e-8
  reference       -5.9604641e-8 (exact)
  error           3.553e-15
  bound           7.106e-15 (bound / error = 2.00)
  premises        3 hold, 0 do not, 0 not evaluated
  bound / |reference| = 1.19e-7: the bound fixes the sign of the result.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check stable_mixedError (5.9604645e-8 : Binary32)

-- Away from the cancellation the bound of the first form fixes the sign.
/--
info: evaluated at 1 input
  computed value  -3.3333331e-1
  reference       -3.3333333e-1 (exact)
  error           1.987e-8
  bound           9.935e-8 (bound / error = 5.00)
  premises        3 hold, 0 do not, 0 not evaluated
  bound / |reference| = 2.98e-7: the bound fixes the sign of the result.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check cancelling_mixedError (0.5 : Binary32)

-- Inputs that are not given are sampled; the report is at the worst sampled input.
/--
info: evaluated at 20 inputs; the largest bound over magnitude is at
  n := 4
  x := [8594374e-5, 6049893e-9, 2566372e-8, 8692913e-10]
  y := [-4367066e-9, -7328469e-6, -4131792e-10, 8187806e-4]
  computed value  2.9208982e-1
  reference       2.9208979e-1 (exact)
  error           2.797e-8
  bound           1.573e-7 (bound / error = 5.62)
  premises        1 hold, 0 do not, 1 not evaluated
  bound / |reference| = 5.38e-7: the bound fixes the sign of the result at every evaluated
  input satisfying the premises.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check dot_mixedError

/--
info: evaluated at 5 inputs; the largest bound over magnitude is at
  n := 3
  x := [-2066493e-8, -2558406e-7, -2852539e-10]
  y := [-8615838e-4, -2768442e-10, 9538451e-7]
  computed value  1.7804367e1
  reference       1.7804368e1 (exact)
  error           9.130e-7
  bound           4.245e-6 (bound / error = 4.65)
  premises        2 hold, 0 do not, 0 not evaluated
  bound / |reference| = 2.38e-7: the bound fixes the sign of the result at every evaluated
  input satisfying the premises.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check (samples := 5) (size := 3) dot_closed

-- The command compiles the program once for its sampled inputs and runs it at each of them. The
-- compiled program is not left in the environment.
run_meta do
  let left : Nat := (← Lean.getEnv).constants.map₂.foldl (init := 0) fun count name _ =>
    if name.components.any (·.toString.startsWith "_roundoffCheck") then count + 1 else count
  unless left == 0 do throwError "{left} compiled programs are left in the environment"

-- Given inputs at another format.
/--
info: evaluated at 1 input
  computed value  -1.2000000e1
  reference       -1.2000000e1 (exact)
  error           0
  bound           4.663e-15
  premises        1 hold, 0 do not, 1 not evaluated
  bound / |reference| = 3.89e-16: the bound fixes the sign of the result where the premises hold.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check dot_mixedError (n := 2) (![1.5, -2.25] : Fin 2 → Binary64) ![4, 8]

/-- A native program. -/
def nativeAxpy (a x y : Float32) : Float32 := a * x + y

/-- The mixed theorem of the native program. -/
roundoff mixed theorem nativeAxpy_mixedError :=
  fun (a x y : Float32) =>
    ExecFloat.Binary.toReal (ExecFloat.Binary.ofFloat32 (nativeAxpy a x y) : Binary32)

-- `3 * 5 - 15` is exactly zero, which no bound with a nonzero budget separates from zero.
/--
warning: evaluated at 1 input
  computed value  0
  reference       0 (exact)
  error           0
  bound           8.941e-7
  premises        1 hold, 0 do not, 0 not evaluated
  The bound is at least the magnitude 0 of the reference: there the theorem does not fix the sign
  of the result.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check nativeAxpy_mixedError (Float32.ofNat 3) (Float32.ofNat 5) (-(Float32.ofNat 15))

/-- A term of a relative entropy: logarithms of nearby values cancel. -/
def logRatio (p q : Binary32) : Binary32 :=
  p * (ExecFloat.Binary.CorrectlyRounded.log p - ExecFloat.Binary.CorrectlyRounded.log q)

/-- The mixed theorem of the term. -/
roundoff mixed theorem logRatio_mixedError :=
  fun (p q : Binary32) (hp : 0 < ExecFloat.Binary.toReal p) (hq : 0 < ExecFloat.Binary.toReal q) =>
    ExecFloat.Binary.toReal (logRatio p q)

-- The reference has logarithms, so it is enclosed, not exact.
/--
warning: evaluated at 1 input
  computed value  -2.9802322e-8
  reference       -2.9802321e-8 (enclosed)
  error           1.776e-15
  bound           4.132e-8 (bound / error = 2.33e7)
  premises        3 hold, 0 do not, 0 not evaluated
  The bound is at least the magnitude 2.980e-8 of the reference: there the theorem does not fix
  the sign of the result.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check logRatio_mixedError (0.25 : Binary32) (0.25000003 : Binary32)

/--
info: evaluated at 1 input
  computed value  -2.7465308e-1
  reference       -2.7465307e-1 (enclosed)
  error           4.959e-9
  bound           5.769e-8 (bound / error = 1.16e1)
  premises        3 hold, 0 do not, 0 not evaluated
  bound / |reference| = 2.10e-7: the bound fixes the sign of the result.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check logRatio_mixedError (0.25 : Binary32) (0.75 : Binary32)

section Directed

variable {format : FloatFormat} {plan : Configured.StoragePlan format} {code : Type}
  [ExecFloat.ModelCodec plan (Model format) code]
  [ExecFloat.Backend.PolicyFor (Configured.Family format code plan)]

local notation "Value" => ExecFloat (Configured.Family format code plan)

/-- The lower endpoint of `x * y + z`: both operations round toward negative infinity. -/
def lowerAffine (x y z : Value) : Value :=
  ExecFloat.Binary.add (ExecFloat.Binary.mul x y (mode := .down)) z (mode := .down)

/-- The mixed theorem of the lower endpoint. -/
roundoff mixed theorem lowerAffine_mixedError :=
  fun (x y z : Value) (hformat : format.isIEEE = true) =>
    ExecFloat.Binary.toReal (lowerAffine x y z)

end Directed

-- A program in a directed attribute: the computed endpoint is below the reference, and the
-- bound uses the unit roundoff of the attribute, twice that of the format.
/--
info: evaluated at 1 input
  computed value  7.2999996e-1
  reference       7.2999999e-1 (exact)
  error           3.025e-8
  bound           9.060e-8 (bound / error = 3.00)
  premises        2 hold, 0 do not, 0 not evaluated
  bound / |reference| = 1.24e-7: the bound fixes the sign of the result.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check lowerAffine_mixedError (0.1 : Binary32) (0.3 : Binary32) (0.7 : Binary32)

/-- A learning rate and a weight: a record of data. -/
structure Step (α : Type) where
  /-- The rate. -/
  rate : α
  /-- The weight. -/
  weight : α

/-- Three entries behind a definition, which the command does not read as a function on `Fin 3`. -/
def Triple (α : Type) : Type := Fin 3 → α

/-- A triple from its entries. -/
def Triple.ofEntries {α : Type} (x y z : α) : Triple α := fun i => [x, y, z].getD i.val x

/-- A value with a proof beside it, which only a builder can supply. -/
structure Guarded (α : Type) where
  /-- The value. -/
  value : α
  /-- A fact about the record. -/
  fact : 0 < 1

/-- A value with a positive count beside it. -/
structure Counted (α : Type) where
  /-- The count. -/
  count : Nat
  /-- The count is positive. -/
  positive : 0 < count
  /-- The value. -/
  value : α

section Inputs

variable {format : FloatFormat} {plan : Configured.StoragePlan format} {code : Type}
  [ExecFloat.ModelCodec plan (Model format) code]
  [ExecFloat.Backend.PolicyFor (Configured.Family format code plan)]

local notation "Value" => ExecFloat (Configured.Family format code plan)

/-- A product and a sum. -/
def affine (x y : Value) : Value := x * y + 1

/-- The absolute theorem of the product and sum: its budget is a sum of half ulps. -/
roundoff theorem affine_error :=
  fun (x y : Value) (hformat : format.isIEEE = true) => ExecFloat.Binary.toReal (affine x y)

/-- A sum or a product, as a Boolean input says. -/
def select (sum : Bool) (x y : Value) : Value := if sum then x + y else x * y

/-- The mixed theorem of the selection. -/
roundoff mixed theorem select_mixedError :=
  fun (sum : Bool) (x y : Value) (hformat : format.isIEEE = true) =>
    ExecFloat.Binary.toReal (select sum x y)

/-- The absolute theorem of the selection. -/
roundoff theorem select_error :=
  fun (sum : Bool) (x y : Value) (hformat : format.isIEEE = true) =>
    ExecFloat.Binary.toReal (select sum x y)

/-- The sum of the two parts of a pair. -/
def pairSum (p : Value × Value) : Value := p.1 + p.2

/-- The mixed theorem of the pair sum. -/
roundoff mixed theorem pairSum_mixedError :=
  fun (p : Value × Value) (hformat : format.isIEEE = true) =>
    ExecFloat.Binary.toReal (pairSum p)

/-- One step of gradient descent on `weight ^ 2 / 2`. -/
def update (s : Step Value) : Value := s.weight - s.rate * s.weight

/-- The mixed theorem of the step. -/
roundoff mixed theorem update_mixedError :=
  fun (s : Step Value) (hformat : format.isIEEE = true) => ExecFloat.Binary.toReal (update s)

/-- The sum of a triple. -/
def total (v : Triple Value) : Value := v 0 + v 1 + v 2

/-- The mixed theorem of the sum of a triple. -/
roundoff mixed theorem total_mixedError :=
  fun (v : Triple Value) (hformat : format.isIEEE = true) => ExecFloat.Binary.toReal (total v)

/-- Twice a guarded value. -/
def twice (g : Guarded Value) : Value := g.value + g.value

/-- The mixed theorem of twice a guarded value. -/
roundoff mixed theorem twice_mixedError :=
  fun (g : Guarded Value) (hformat : format.isIEEE = true) => ExecFloat.Binary.toReal (twice g)

/-- Twice a counted value. -/
def twiceCounted (c : Counted Value) : Value := c.value + c.value

/-- The mixed theorem of twice a counted value. -/
roundoff mixed theorem twiceCounted_mixedError :=
  fun (c : Counted Value) (hformat : format.isIEEE = true) =>
    ExecFloat.Binary.toReal (twiceCounted c)

end Inputs

-- An absolute bound is a sum of half ulps. The ulp of a real is defined by a branch on that real
-- and by its exponent, a logarithm: the command reads both from the value.
/--
info: evaluated at 1 input
  computed value  4.7500000
  reference       4.7500000 (exact)
  error           0
  bound           4.173e-7
  premises        2 hold, 0 do not, 0 not evaluated
  bound / |reference| = 8.78e-8: the bound fixes the sign of the result.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check affine_error (1.5 : Binary32) (2.5 : Binary32)

/--
info: evaluated at 20 inputs; the largest bound over magnitude is at
  x := -3289144e-9
  y := -6857042e-10
  computed value  1.0000023
  reference       1.0000023 (exact)
  error           9.597e-9
  bound           1.193e-7 (bound / error = 1.24e1)
  premises        2 hold, 0 do not, 0 not evaluated
  bound / |reference| = 1.19e-7: the bound fixes the sign of the result at every evaluated
  input satisfying the premises.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check affine_error

-- A program that branches on a Boolean input has one premise for each branch, an implication.
-- The command settles the implication whose branch is taken, and counts the other as holding.
/--
info: evaluated at 1 input
  computed value  4.0000000
  reference       4.0000000 (exact)
  error           0
  bound           2.385e-7
  premises        2 hold, 0 do not, 0 not evaluated
  bound / |reference| = 5.96e-8: the bound fixes the sign of the result.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check select_mixedError true (1.5 : Binary32) (2.5 : Binary32)

-- A Boolean input that is not given is drawn.
/--
info: evaluated at 20 inputs; the largest bound over magnitude is at
  sum := false
  x := -8310766e-10
  y := -2995202e-7
  computed value  2.4892422e-4
  reference       2.4892422e-4 (exact)
  error           2.311e-12
  bound           1.484e-11 (bound / error = 6.42)
  premises        2 hold, 0 do not, 0 not evaluated
  bound / |reference| = 5.96e-8: the bound fixes the sign of the result at every evaluated
  input satisfying the premises.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check select_mixedError

/--
info: evaluated at 1 input
  computed value  3.7500000
  reference       3.7500000 (exact)
  error           0
  bound           1.193e-7
  premises        2 hold, 0 do not, 0 not evaluated
  bound / |reference| = 3.18e-8: the bound fixes the sign of the result.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check select_error false (1.5 : Binary32) (2.5 : Binary32)

-- A pair and a record of data are sampled part by part.
/--
info: evaluated at 20 inputs; the largest bound over magnitude is at
  p := (-3289144e-9, -6857042e-10)
  computed value  -3.9748484e-3
  reference       -3.9748482e-3 (exact)
  error           2.328e-10
  bound           2.370e-10 (bound / error = 1.02)
  premises        2 hold, 0 do not, 0 not evaluated
  bound / |reference| = 5.96e-8: the bound fixes the sign of the result at every evaluated
  input satisfying the premises.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check pairSum_mixedError

/--
info: evaluated at 20 inputs; the largest bound over magnitude is at
  s := Step.mk 9538451e-7 -9366951e-5
  computed value  -4.3233109
  reference       -4.3233084 (exact)
  error           2.465e-6
  bound           5.584e-6 (bound / error = 2.27)
  premises        2 hold, 0 do not, 0 not evaluated
  bound / |reference| = 1.29e-6: the bound fixes the sign of the result at every evaluated
  input satisfying the premises.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check update_mixedError

-- A type the command cannot sample is named, with what to do. A record with a proof field is one:
-- a placeholder for the proof could mislead the compiled program.
/--
error: roundoff_check: no sampled input of type `Triple …`. The command samples a type with
decimal literals, a natural number, an integer, a Boolean, an index of `Fin n`, and pairs,
options, lists, arrays, functions on `Fin n` and records of these. Give the argument to the
theorem, or register a function that builds the type from such arguments (`Extension.samples`).
-/
#guard_msgs (whitespace := lax) in
#roundoff_check total_mixedError

/--
error: roundoff_check: no sampled input of type `Guarded …`. The command samples a type with
decimal literals, a natural number, an integer, a Boolean, an index of `Fin n`, and pairs,
options, lists, arrays, functions on `Fin n` and records of these. Give the argument to the
theorem, or register a function that builds the type from such arguments (`Extension.samples`).
-/
#guard_msgs (whitespace := lax) in
#roundoff_check twice_mixedError

section Builder

/-- Triples are sampled through their entries. -/
@[local roundoff_extension] meta def tripleSamples : Roundoff.Extension :=
  { samples := #[``Triple.ofEntries] }

-- With a registered builder the same theorem is checked at sampled entries.
/--
info: evaluated at 20 inputs; the largest bound over magnitude is at
  v := Triple.ofEntries -6146907e-5 6330866e-8 1769243e-5
  computed value  -4.3713333e1
  reference       -4.3713331e1 (exact)
  error           1.855e-6
  bound           6.266e-6 (bound / error = 3.38)
  premises        2 hold, 0 do not, 0 not evaluated
  bound / |reference| = 1.43e-7: the bound fixes the sign of the result at every evaluated
  input satisfying the premises.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check total_mixedError

/-- Counted values are sampled through their constructor, which takes `0 < count`. -/
@[local roundoff_extension] meta def countedSamples : Roundoff.Extension :=
  { samples := #[``Counted.mk] }

-- The premise of a builder is evaluated at its sampled arguments: with a count of zero no sampled
-- input exists.
/--
error: roundoff_check: none of the 20 sampled inputs meets the premises of the theorem and of the
builders of its inputs, such as
  0 < 0
give inputs that do
-/
#guard_msgs (whitespace := lax) in
#roundoff_check (size := 0) twiceCounted_mixedError

end Builder

/-- A theorem that is not a roundoff bound. -/
theorem notABound (x : ℝ) : x = x := rfl

/--
error: roundoff_check: `notABound` states no bound. The command reads a conclusion `|value -
reference| ≤ bound` or `MixedError value reference relative absolute`, as `roundoff theorem`,
`roundoff mixed theorem` and `roundoff closed theorem` generate.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check notABound

/-! ## Values far from one -/

/-- A binary64 product. -/
roundoff mixed theorem product64_mixedError :=
  fun (x y : Binary64) => ExecFloat.Binary.toReal (x * y)

-- At `1e-60` the reference, the error and the bound `u * |x y| + η` are exact rationals far
-- below `2 ^ -320`, and the bound fixes the sign of the result.
/--
info: evaluated at 1 input
  computed value  1.0000000e-120
  reference       1.0000000e-120 (exact)
  error           3.774e-137
  bound           1.111e-136 (bound / error = 2.94)
  premises        1 hold, 0 do not, 0 not evaluated
  bound / |reference| = 1.11e-16: the bound fixes the sign of the result.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check product64_mixedError (1e-60 : Binary64) (1e-60 : Binary64)

/-- The closed bound of a binary128 product and sum. -/
roundoff closed theorem affine128_closed :=
  fun (x y z : Binary128) => ExecFloat.Binary.toReal (x * y + z)

/--
info: evaluated at 1 input
  computed value  1.0000000e-140
  reference       1.0000000e-140 (exact)
  error           4.622e-175
  bound           1.926e-174 (bound / error = 4.17)
  premises        1 hold, 0 do not, 0 not evaluated
  bound / |reference| = 1.93e-34: the bound fixes the sign of the result.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check affine128_closed (1e-70 : Binary128) (1e-70 : Binary128) (0 : Binary128)

/-- The correctly rounded binary64 exponential. -/
roundoff mixed theorem exp64_mixedError :=
  fun (x : Binary64) => ExecFloat.Binary.toReal (ExecFloat.Binary.CorrectlyRounded.exp x)

-- The exponential of `-700` is enclosed with the precision relative to its value.
/--
info: evaluated at 1 input
  computed value  9.8596765e-305
  reference       9.8596765e-305 (enclosed)
  error           8.488e-322
  bound           1.095e-320 (bound / error = 1.29e1)
  premises        1 hold, 0 do not, 0 not evaluated
  bound / |reference| = 1.11e-16: the bound fixes the sign of the result.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check exp64_mixedError (-700 : Binary64)

-- Precision is relative: a dyadic value stays exact however small, and a long one keeps its
-- significant bits.
open Roundoff.Check in
run_cmd do
  let tiny : ℚ := 1 / 2 ^ 1075
  let kept := (Range.point tiny).trim
  unless kept.lower == tiny && kept.upper == tiny do
    throwError "the underflow allowance of binary64 is rounded"
  let long : ℚ := tiny / 3 ^ 500
  let trimmed := (Range.point long).trim
  unless trimmed.lower ≤ long && long ≤ trimmed.upper && trimmed.lower < trimmed.upper &&
      (trimmed.upper - trimmed.lower) * 2 ^ 318 ≤ long do
    throwError "a long endpoint below 2 ^ -320 loses its relative precision"

-- A reference that may be zero comes after every ratio of the bound to the magnitude of the
-- reference, however large, in the order of the reported inputs.
open Roundoff.Check in
run_cmd do
  let outcome (reference : ℚ) : Outcome :=
    { computed := some (.point 1), reference := .point reference, bound := .point 1
      premises := (0, 0, 0) }
  unless (outcome (1 / 10 ^ 40)).below (outcome 0) && !(outcome 0).below (outcome (1 / 10 ^ 40)) do
    throwError "a reference of 1e-40 comes after a reference of zero"

/-! ## Literals, zero bounds, overflow and undecided verdicts -/

/-- A closed bound with a literal that binary64 does not represent: its reference rounds the
literal, `Model.roundAt FloatFormat.binary64 ↑0.1`. -/
roundoff closed theorem tenth_closed :=
  fun (x : Binary64) => ExecFloat.Binary.toReal (x * 0.1)

/--
info: evaluated at 1 input
  computed value  3.0000000e-1
  reference       3.0000000e-1 (exact)
  error           2.776e-17
  bound           3.331e-17 (bound / error = 1.20)
  premises        1 hold, 0 do not, 0 not evaluated
  bound / |reference| = 1.11e-16: the bound fixes the sign of the result.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check tenth_closed (3 : Binary64)

/-- `x - x` is exactly zero. -/
roundoff mixed theorem selfDifference_mixedError :=
  fun (x : Binary32) => ExecFloat.Binary.toReal (x - x)

-- A zero bound fixes the result, here zero.
/--
info: evaluated at 1 input
  computed value  0
  reference       0 (exact)
  error           0
  bound           0
  premises        1 hold, 0 do not, 0 not evaluated
  the bound is zero: the theorem fixes the result itself.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check selfDifference_mixedError (1.5 : Binary32)

/-- The absolute theorem of a product and a sum. -/
roundoff theorem affine32_error :=
  fun (x y z : Binary32) => ExecFloat.Binary.toReal (x * y + z)

-- The product overflows: the absolute theorem names the premise that fails, and its budget reads
-- the infinite product as zero, as `toReal` does.
/--
warning: evaluated at 1 input
  computed value  not finite
  reference       3.4028237e38 (exact)
  bound           2.029e31
  premises        0 hold, 1 do not, 0 not evaluated
  this premise does not hold, so the theorem says nothing here:
  (18446744e12 * 18446744e12 + 1).isFinite = true ∧ (18446744e12 * 18446744e12).isFinite = true
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check affine32_error (1.8446744e19 : Binary32) (1.8446744e19 : Binary32) (1 : Binary32)

/-- An observation under another function, whose computed value is irrational. -/
roundoff mixed theorem rootOfSum_mixedError :=
  fun (x : Binary64) => Real.sqrt (ExecFloat.Binary.toReal (x + 1))

-- The computed value is `√2`, finite and enclosed, and so is its distance to the same reference.
/--
info: evaluated at 1 input
  computed value  1.4142136 (enclosed)
  reference       1.4142136 (enclosed)
  error           at most 5.327e-1542
  bound           7.851e-17
  premises        1 hold, 0 do not, 0 not evaluated
  bound / |reference| = 5.55e-17: the bound fixes the sign of the result.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check rootOfSum_mixedError (1 : Binary64)

/-- A bound that equals the magnitude of its reference, which no enclosure separates. -/
theorem rootBound : |(0 : ℝ) - Real.sqrt 2| ≤ Real.sqrt 2 := by
  rw [zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg 2)]

/--
warning: evaluated at 1 input
  computed value  0
  reference       1.4142136 (enclosed)
  error           1.414
  bound           1.415 (bound / error = 1.00)
  premises        0 hold, 0 do not, 0 not evaluated
  The enclosures of the bound and of the reference do not settle whether the bound is below the
  magnitude of the reference, even with 5120 bits.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check rootBound

/-- Two guarded cases whose guards no enclosure settles; the first case cannot hold. -/
theorem undecidedCases :
    ((Real.sqrt 2 < Real.sqrt 2) → |(0 : ℝ) - 1| ≤ 0) ∧
      ((¬ (Real.sqrt 2 < Real.sqrt 2)) → |(0 : ℝ) - 0| ≤ 0) :=
  ⟨fun h => absurd h (lt_irrefl _), fun _ => by simp⟩

-- The case whose bound the computed value misses cannot apply, and the other one is reported.
/--
info: evaluated at 1 input
  computed value  0
  reference       0 (exact)
  error           0
  bound           0
  premises        0 hold, 0 do not, 1 not evaluated
  the bound is zero: the theorem fixes the result itself where the premises hold.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check undecidedCases

/-- The same two cases with the negated guard first. -/
theorem undecidedNegatedFirst :
    ((¬ (Real.sqrt 2 < Real.sqrt 2)) → |(0 : ℝ) - 0| ≤ 0) ∧
      ((Real.sqrt 2 < Real.sqrt 2) → |(0 : ℝ) - 1| ≤ 0) :=
  ⟨undecidedCases.2, undecidedCases.1⟩

-- The order of the cases does not matter: they are one part, with the same report.
/--
info: evaluated at 1 input
  computed value  0
  reference       0 (exact)
  error           0
  bound           0
  premises        0 hold, 0 do not, 1 not evaluated
  the bound is zero: the theorem fixes the result itself where the premises hold.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check undecidedNegatedFirst

/-- Two cases with different values and no error, whose guards no enclosure settles. -/
theorem tiedCases :
    ((Real.sqrt 2 < Real.sqrt 2) → |(1 : ℝ) - 1| ≤ 0) ∧
      ((¬ (Real.sqrt 2 < Real.sqrt 2)) → |(2 : ℝ) - 2| ≤ 0) :=
  ⟨fun _ => by simp, fun _ => by simp⟩

/-- The same two cases with the negated guard first. -/
theorem tiedNegatedFirst :
    ((¬ (Real.sqrt 2 < Real.sqrt 2)) → |(2 : ℝ) - 2| ≤ 0) ∧
      ((Real.sqrt 2 < Real.sqrt 2) → |(1 : ℝ) - 1| ≤ 0) :=
  ⟨tiedCases.2, tiedCases.1⟩

-- Neither case has the larger ratio, so the report has the values of both, in either order.
/--
info: evaluated at 1 input
  computed value  1.0000000 or 2.0000000
  reference       1.0000000 (exact) or 2.0000000 (exact)
  error           0
  bound           0
  premises        0 hold, 0 do not, 1 not evaluated
  The evaluation does not settle which case of the statement applies here, and reports every case
  with the larger bound over magnitude.
  the bound is zero: the theorem fixes the result itself where the premises hold.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check tiedCases

/--
info: evaluated at 1 input
  computed value  1.0000000 or 2.0000000
  reference       1.0000000 (exact) or 2.0000000 (exact)
  error           0
  bound           0
  premises        0 hold, 0 do not, 1 not evaluated
  The evaluation does not settle which case of the statement applies here, and reports every case
  with the larger bound over magnitude.
  the bound is zero: the theorem fixes the result itself where the premises hold.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check tiedNegatedFirst

/-- Two guarded cases whose guards no enclosure settles, the first with a bound that the computed
value misses where its own premise `False` does not hold. -/
theorem vacuousMiss :
    ((∀ n : ℕ, n = n) → ((False → |(1 : ℝ) - 0| ≤ 0) ∧ |(2 : ℝ) - 1| ≤ 1)) ∧
      (¬ (∀ n : ℕ, n = n) → |(1 : ℝ) - 1| ≤ 0) :=
  ⟨fun _ => ⟨False.elim, by norm_num⟩, fun h => absurd (fun _ => rfl) h⟩

-- That miss rules out no case, and the second part keeps the bound `1` of the first case.
/--
warning: part 1 of 2 of the conclusion: evaluated at 1 input
  computed value  1.0000000
  reference       0 (exact) or 1.0000000 (exact)
  error           1.000 or 0
  bound           0 (bound / error = 0) or 0
  premises        0 hold, 1 do not, 1 not evaluated
  this premise does not hold, so this part of the theorem says nothing here:
  False
  The evaluation does not settle which case of the statement applies here, and reports every case
  with the larger bound over magnitude.
  This is a report at the inputs above, not a proof.
---
warning: part 2 of 2 of the conclusion: evaluated at 1 input
  computed value  2.0000000
  reference       1.0000000 (exact)
  error           1.000
  bound           1.000 (bound / error = 1.00)
  premises        0 hold, 0 do not, 1 not evaluated
  The evaluation does not settle which case of the statement applies here, and reports the case
  with the larger bound over magnitude.
  The bound is at least the magnitude 1.000 of the reference: there this part of the theorem does
  not fix the sign of the result.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check vacuousMiss

/-- A negative power of zero, which is zero in Lean. -/
theorem inverseZero : |(0 : ℝ) - (0 : ℝ) ^ (-1 : ℤ)| ≤ 0 := by
  norm_num

/--
info: evaluated at 1 input
  computed value  0
  reference       0 (exact)
  error           0
  bound           0
  premises        0 hold, 0 do not, 0 not evaluated
  the bound is zero: the theorem fixes the result itself.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check inverseZero

/-- A statement about an option of an empty type, whose only value is `none`. -/
theorem emptyOption (_input : Option (Fin 0)) : |(1 : ℝ) - 1| ≤ 0 := by
  norm_num

/--
info: evaluated at 1 input; the largest bound over magnitude is at
  _input := none
  computed value  1.0000000
  reference       1.0000000 (exact)
  error           0
  bound           0
  premises        0 hold, 0 do not, 0 not evaluated
  the bound is zero: the theorem fixes the result itself.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check (samples := 1) emptyOption

/-- A bound that is zero where an option of a Boolean is `some` and one where it is `none`, beside
an option of a type with no value that the sampler names. -/
theorem optionBound (o : Option Bool) (_input : Option (Fin 0 ⊕ Fin 0)) :
    |(1 : ℝ) - 1| ≤ if o.isSome then 0 else 1 := by
  split <;> simp

-- Both constructors of an option are sampled, and `none` stands where no payload is sampled.
/--
warning: evaluated at 20 inputs; the largest bound over magnitude is at
  o := none
  _input := none
  computed value  1.0000000
  reference       1.0000000 (exact)
  error           0
  bound           1.000
  premises        0 hold, 0 do not, 0 not evaluated
  The bound is at least the magnitude 1.000 of the reference at 12 of 20 inputs: there the theorem
  does not fix the sign of the result.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check optionBound

/-! ## Conclusions with several bounds, and ratios near one -/

/-- Two bounds: the first fixes its result, and the second is as large as its reference or larger
where `|x| ≤ |2 * y - x|`. -/
theorem twoBounds (x y : ℝ) : |x - x| ≤ 0 ∧ |2 * y - x| ≤ |2 * y - x| := by simp

/--
info: part 1 of 2 of the conclusion: evaluated at 1 input
  computed value  1.0000000
  reference       1.0000000 (exact)
  error           0
  bound           0
  premises        0 hold, 0 do not, 0 not evaluated
  the bound is zero: this part of the theorem fixes the result itself.
  This is a report at the inputs above, not a proof.
---
warning: part 2 of 2 of the conclusion: evaluated at 1 input
  computed value  6.0000000
  reference       1.0000000 (exact)
  error           5.000
  bound           5.000 (bound / error = 1.00)
  premises        0 hold, 0 do not, 0 not evaluated
  The bound is at least the magnitude 1.000 of the reference: there this part of the theorem does
  not fix the sign of the result.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check twoBounds 1 3

/-- The two cases of a branch, the first with a bound beside a conjunct that states none. -/
theorem branchBounds (b : Bool) :
    (b = true → |(4 : ℝ) - 4| ≤ 1 ∧ b = true) ∧ (¬ b = true → |(4 : ℝ) - 4| ≤ 2) := by
  refine ⟨fun h => ⟨by simp, h⟩, fun _ => by simp⟩

-- The cases are one bound, and the conjunct that is not read is counted.
/--
info: evaluated at 1 input
  computed value  4.0000000
  reference       4.0000000 (exact)
  error           0
  bound           1.000
  premises        1 hold, 0 do not, 0 not evaluated
  1 more conjunct of the conclusion states no bound on the result, and the command does not read it.
  bound / |reference| = 2.50e-1: the bound fixes the sign of the result.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check branchBounds true

/-- Two cases of a branch that 320 bits do not settle and 1280 bits do: the second one applies. -/
theorem settledCases :
    (Real.sqrt (1 + 1 / 2 ^ 700) ≤ 1 → |(4 : ℝ) - 4| ≤ 1 ∧ |(4 : ℝ) - 4| ≤ 5) ∧
      (¬ Real.sqrt (1 + 1 / 2 ^ 700) ≤ 1 → |(4 : ℝ) - 4| ≤ 2) := by
  simp

-- Only the bound of the case that applies is reported.
/--
info: evaluated at 1 input
  computed value  4.0000000
  reference       4.0000000 (exact)
  error           0
  bound           2.000
  premises        1 hold, 0 do not, 0 not evaluated
  bound / |reference| = 5.00e-1: the bound fixes the sign of the result.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check settledCases

/-- A bound just below the magnitude of its reference. -/
theorem nearOne : |(1 : ℝ) - 1| ≤ 99999 / 100000 := by norm_num

/--
info: evaluated at 1 input
  computed value  1.0000000
  reference       1.0000000 (exact)
  error           0
  bound           1.000
  premises        0 hold, 0 do not, 0 not evaluated
  bound / |reference| is between 9.99e-1 and 1: the bound fixes the sign of the result.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check nearOne

/-- A bound whose condition no enclosure settles, so that only the hull of its two values is
known: the ratio is `1 / 2`. -/
theorem hullBound :
    |(1 : ℝ) - 1| ≤ if Real.sqrt 2 * Real.sqrt 2 = 2 then 1 / 2 else 99999 / 100000 := by
  rw [Real.mul_self_sqrt (by norm_num)]; norm_num

-- The ratio is printed as the enclosure that the evaluation gives.
/--
info: evaluated at 1 input
  computed value  1.0000000
  reference       1.0000000 (exact)
  error           0
  bound           in [5.000e-1, 1.000]
  premises        0 hold, 0 do not, 0 not evaluated
  bound / |reference| is in [5.00e-1, 1.00]: the bound fixes the sign of the result.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check hullBound

/-- A bound equal to the error. -/
theorem tightBound : |(4 / 3 : ℝ) - 1| ≤ 1 / 3 := by norm_num

-- The bound is rounded up, so the printed bound is at least the error.
/--
info: evaluated at 1 input
  computed value  1.3333333
  reference       1.0000000 (exact)
  error           3.333e-1
  bound           3.334e-1 (bound / error = 1.00)
  premises        0 hold, 0 do not, 0 not evaluated
  bound / |reference| = 3.33e-1: the bound fixes the sign of the result.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check tightBound

/-! ## Values that the first precision does not settle

An enclosure to 320 bits can be too wide for the evaluation to go on, for an integer rounding it
does not determine and for a divisor or the argument of a logarithm it does not separate from
zero, or leave a premise open. The statement is then evaluated at the next precision. An error is
reported only where no precision gets through. -/

/-- `⌊√(1 - 2 ^ -700)⌋ = 0`, although the enclosure of the root to 320 bits reaches one. -/
theorem floorBelowOne : |((⌊Real.sqrt (1 - 1 / 2 ^ 700)⌋ : ℤ) : ℝ) - 0| ≤ 0 := by
  have h : ⌊Real.sqrt (1 - 1 / 2 ^ 700)⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [Real.sqrt_lt' one_pos]
    norm_num
  rw [h]
  simp

/--
info: evaluated at 1 input
  computed value  0
  reference       0 (exact)
  error           0
  bound           0
  premises        0 hold, 0 do not, 0 not evaluated
  the bound is zero: the theorem fixes the result itself.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check floorBelowOne

/-- The same floor as a premise, which holds. -/
theorem floorGuard : ⌊Real.sqrt (1 - 1 / 2 ^ 700)⌋ = 0 → |(1 : ℝ) - 1| ≤ 0 := fun _ => by simp

/--
info: evaluated at 1 input
  computed value  1.0000000
  reference       1.0000000 (exact)
  error           0
  bound           0
  premises        1 hold, 0 do not, 0 not evaluated
  the bound is zero: the theorem fixes the result itself.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check floorGuard

/-- A quotient by `√(1 + 2 ^ -700) - 1`, which the enclosures to 320 bits do not separate from
zero. -/
theorem nearPole :
    |1 / (Real.sqrt (1 + 1 / 2 ^ 700) - 1) - 1 / (Real.sqrt (1 + 1 / 2 ^ 700) - 1)| ≤ 0 := by
  simp

/--
info: evaluated at 1 input
  computed value  1.0520272e211 (enclosed)
  reference       1.0520272e211 (enclosed)
  error           at most 2.242e-1330
  bound           0
  premises        0 hold, 0 do not, 0 not evaluated
  the bound is zero: the theorem fixes the result itself.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check nearPole

/-- The logarithm of the same small value. -/
theorem nearZeroLog :
    |Real.log (Real.sqrt (1 + 1 / 2 ^ 700) - 1) - Real.log (Real.sqrt (1 + 1 / 2 ^ 700) - 1)|
      ≤ 0 := by
  simp

/--
info: evaluated at 1 input
  computed value  -4.8589617e2 (enclosed)
  reference       -4.8589617e2 (enclosed)
  error           at most 3.903e-1219
  bound           0
  premises        0 hold, 0 do not, 0 not evaluated
  the bound is zero: the theorem fixes the result itself.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check nearZeroLog

/-- A quotient by `√2 - √2`, which is zero, so that no enclosure separates it from zero. -/
theorem zeroPole : |1 / (Real.sqrt 2 - Real.sqrt 2) - 0| ≤ 0 := by simp

/--
error: roundoff_check: no input could be evaluated: roundoff_check: the divisor `√2 - √2` is not
separated from zero
-/
#guard_msgs (whitespace := lax) in
#roundoff_check zeroPole

/-! ## The spacing of a grid at zero -/

/-- Gradual underflow with least exponent `-3` and precision `2`, written out instead of named. -/
def writtenOut (e : ℤ) : ℤ := max (e - 2) (-3)

open Lean Meta Elab in
-- The exponent of the spacing at zero is the least exponent of a fixed grid and of gradual
-- underflow, however low, and the threshold of abrupt underflow. A grid of fixed precision has
-- no least exponent. The exponent function of a descriptor is gradual underflow. A function of
-- no family is not classified, also when it has a least exponent.
run_cmd Command.liftTermElabM do
  let exponent (function : TSyntax `term) : TermElabM (Option (Option Expr)) := do
    let fexp ← Term.elabTerm function (some (← mkArrow (mkConst ``Int) (mkConst ``Int)))
    Term.synthesizeSyntheticMVarsNoPostponing
    Roundoff.Check.ulpZeroExponent? (← instantiateMVars fexp)
  let is (function : TSyntax `term) (value : Int) : TermElabM Unit := do
    let some (some found) ← exponent function | throwError "{function} has no least exponent"
    let least ← (Roundoff.Check.integer found).run' {}
    unless least == value do throwError "{function} gives {least}, not {value}"
  is (← `(Formats.Flocq.fixExp (-3))) (-3)
  is (← `(Formats.Flocq.fltExp (-3) 2)) (-3)
  is (← `(Formats.Flocq.fltExp (-(2 ^ 62) - 1) 1)) (-(2 ^ 62) - 1)
  is (← `(Formats.Flocq.ftzExp (-3) 2)) (-2)
  is (← `(Model.fexpOf FloatFormat.binary32)) (-149)
  unless (← exponent (← `(Formats.Flocq.flxExp 2))) == some none do
    throwError "a grid of fixed precision is given a least exponent"
  unless (← exponent (← `(writtenOut))).isNone do
    throwError "a function of no family is classified"

open Lean Meta Elab in
-- The spacing at zero of gradual underflow with least exponent `-3` is `2 ^ -3`, and that of a
-- function of no family is refused.
run_cmd Command.liftTermElabM do
  let spacing (function : TSyntax `term) : TermElabM Roundoff.Check.Range := do
    let term ← Term.elabTerm (← `((@Formats.Flocq.ulp binaryRadix $function
      (Formats.Flocq.validExp_flt (-3) 2 (by norm_num)) 0 : ℝ))) none
    Term.synthesizeSyntheticMVarsNoPostponing
    (Roundoff.Check.real (← instantiateMVars term)).run' {}
  let named ← spacing (← `(Formats.Flocq.fltExp (-3) 2))
  unless named.lower == 1 / 8 && named.upper == 1 / 8 do
    throwError "the spacing at zero is {named.lower}"
  let refused ← try discard (spacing (← `(writtenOut))); pure false catch _ => pure true
  unless refused do throwError "the spacing at zero of a function of no family has a value"

open Lean Meta Elab in
-- The spacing `2 ^ (2 ^ 40)` of a fixed grid is refused as too long to write out at the point `1`,
-- as over an enclosure.
run_cmd Command.liftTermElabM do
  let term ← Term.elabTerm (← `((@Formats.Flocq.ulp binaryRadix (Formats.Flocq.fixExp (2 ^ 40))
    (Formats.Flocq.fixValidExp (2 ^ 40)) 1 : ℝ))) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let term ← instantiateMVars term
  let refused ← try discard ((Roundoff.Check.real term).run' {}); pure false catch _ => pure true
  unless refused do throwError "the spacing 2 ^ (2 ^ 40) at the point 1 has a value"

open Lean Meta Elab in
-- Over an enclosure, the spacing of abrupt underflow with least exponent `-3` and precision `2`
-- drops from `2 ^ -2` below the magnitude `-1` and at zero to `2 ^ -3` at that magnitude: its
-- enclosure over `[0, 3/10]` is `[1/8, 1/4]`. Gradual underflow at the same parameters is
-- monotone, from `2 ^ -3` at zero to `2 ^ -3` at `3/10`. A function of no family is read at each
-- magnitude of a positive enclosure.
run_cmd Command.liftTermElabM do
  let over (function : TSyntax `term) (valid : TSyntax `term) (range : Roundoff.Check.Range) :
      TermElabM Roundoff.Check.Range := do
    let term ← Term.elabTerm (← `((@Formats.Flocq.ulp binaryRadix $function $valid 0 : ℝ))) none
    Term.synthesizeSyntheticMVarsNoPostponing
    let term ← instantiateMVars term
    (do
      let argument ← Roundoff.Check.named range
      Roundoff.Check.real (mkApp term.appFn! argument)).run' {}
  let abrupt ← over (← `(Formats.Flocq.ftzExp (-3) 2))
    (← `(Formats.Flocq.validExp_ftz (-3) 2 (by norm_num))) ⟨0, 3 / 10⟩
  unless abrupt.lower == 1 / 8 && abrupt.upper == 1 / 4 do
    throwError "abrupt underflow over [0, 3/10] gives [{abrupt.lower}, {abrupt.upper}]"
  let gradual ← over (← `(Formats.Flocq.fltExp (-3) 2))
    (← `(Formats.Flocq.validExp_flt (-3) 2 (by norm_num))) ⟨0, 3 / 10⟩
  unless gradual.lower == 1 / 8 && gradual.upper == 1 / 8 do
    throwError "gradual underflow over [0, 3/10] gives [{gradual.lower}, {gradual.upper}]"
  let written ← over (← `(writtenOut))
    (← `(Formats.Flocq.validExp_flt (-3) 2 (by norm_num))) ⟨1 / 2, 3⟩
  unless written.lower == 1 / 4 && written.upper == 1 do
    throwError "the written-out grid over [1/2, 3] gives [{written.lower}, {written.upper}]"

/-! The point tests pin endpoints, not containment outside the logarithm domain. At `q = -1`,
rational division gives `(q - 1) / (q + 1) = 0`, so the old path encloses `log 1`. The range
tests distinguish the empty interval `[2,-1]`, which `log?` accepts, from ranges with a
nonpositive lower bound. -/

open Roundoff.Check in
run_cmd do
  for q in [1 / 2, 1, 2, 0, -1 / 2, -1, -2] do
    let previous := Range.twoArtanh ((q - 1) / (q + 1))
    unless (Range.logPoint q).toInterval == previous.toInterval do
      throwError "changed logarithm endpoints at {q}"
  let reversed : Range := ⟨2, -1⟩
  let some actual := reversed.log? | throwError "reversed positive-lower range was rejected"
  unless actual.lower == (Enclosure.BinaryGrid.log 2 160 gridBits).lo &&
      actual.upper == (Enclosure.BinaryGrid.log 1 160 gridBits).hi do
    throwError "wrong logarithm endpoints for [2,-1]"
  for lower in [0, -1] do
    unless (Range.log? ⟨lower, 2⟩).isNone do
      throwError "accepted the nonpositive logarithm lower bound {lower}"

/-! A wide enclosure prints its lower end rounded down and its upper end rounded up, so the printed
interval contains it: at four digits `[1.23441, 1.23444]` is `[1.234, 1.235]`, and so is its
negation reversed. -/

open Roundoff.Check in
run_cmd do
  let text := (⟨123441 / 100000, 123444 / 100000⟩ : Range).text 4
  unless text == "in [1.234, 1.235]" do throwError "[1.23441, 1.23444] prints as {text}"
  let text := (⟨-123444 / 100000, -123441 / 100000⟩ : Range).text 4
  unless text == "in [-1.235, -1.234]" do throwError "[-1.23444, -1.23441] prints as {text}"

end FloatLibTests.Conformance.BinaryInterchange.RoundoffCheck
