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
  bound           1.192e-7 (bound / error = 2.00)
  premises        3 hold, 0 do not, 0 not evaluated
  The bound is at least the magnitude 5.960e-8 of the reference: there the theorem does not fix
  the sign of the result. The computation cancels, or the bound is not relative to its result.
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
  bound           7.105e-15 (bound / error = 2.00)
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
  bound           9.934e-8 (bound / error = 5.00)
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
  bound           1.572e-7 (bound / error = 5.62)
  premises        1 hold, 0 do not, 1 not evaluated
  bound / |reference| = 5.38e-7: the bound fixes the sign of the result where the premises hold.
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
  bound / |reference| = 2.38e-7: the bound fixes the sign of the result at every input.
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
  of the result. The computation cancels, or the bound is not relative to its result.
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
  bound           4.131e-8 (bound / error = 2.33e7)
  premises        3 hold, 0 do not, 0 not evaluated
  The bound is at least the magnitude 2.980e-8 of the reference: there the theorem does not fix
  the sign of the result. The computation cancels, or the bound is not relative to its result.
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

end Inputs

-- An absolute bound is a sum of half ulps. The ulp of a real is defined by a branch on that real
-- and by its exponent, a logarithm: the command reads both from the value.
/--
info: evaluated at 1 input
  computed value  4.7500000
  reference       4.7500000 (exact)
  error           0
  bound           4.172e-7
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
  bound           1.192e-7 (bound / error = 1.24e1)
  premises        2 hold, 0 do not, 0 not evaluated
  bound / |reference| = 1.19e-7: the bound fixes the sign of the result at every input.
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
  bound           2.384e-7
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
  bound / |reference| = 5.96e-8: the bound fixes the sign of the result at every input.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check select_mixedError

/--
info: evaluated at 1 input
  computed value  3.7500000
  reference       3.7500000 (exact)
  error           0
  bound           1.192e-7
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
  bound           2.369e-10 (bound / error = 1.02)
  premises        2 hold, 0 do not, 0 not evaluated
  bound / |reference| = 5.96e-8: the bound fixes the sign of the result at every input.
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
  bound           5.583e-6 (bound / error = 2.27)
  premises        2 hold, 0 do not, 0 not evaluated
  bound / |reference| = 1.29e-6: the bound fixes the sign of the result at every input.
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
  bound / |reference| = 1.43e-7: the bound fixes the sign of the result at every input.
  This is a report at the inputs above, not a proof.
-/
#guard_msgs (whitespace := lax) in
#roundoff_check total_mixedError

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

end FloatLibTests.Conformance.BinaryInterchange.RoundoffCheck
