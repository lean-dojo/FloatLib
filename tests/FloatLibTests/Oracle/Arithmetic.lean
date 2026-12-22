/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Configured

/-!
# Configured binary arithmetic for the external oracles

The TestFloat and MPFR oracles check the model's arithmetic with `status := true`. They also run
the six operations on the configured types `Binary16`, `Binary32`, `Binary64` and `Binary128` the
way user code calls them without status, `ExecFloat.Binary.add x y (mode := m)` and its siblings,
and compare the result word with their reference. In nearest-even, and for square root in
nearest-away too, that call is the kernel the planner selected for the type, the same
`ExecFloat.add` through `ExecFloat.fma` that the operators run. In the other directions it is the
model operation on the decoded operands, compiled through its bounded `@[csimp]` form.
-/

@[expose] public section

namespace FloatLibTests.Oracle

open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- The six arithmetic operations that the oracles compare. -/
inductive Arithmetic where
  | add
  | sub
  | mul
  | div
  | sqrt
  | fma
  deriving BEq

namespace Arithmetic

/-- The operation's name in the vector files. -/
def label : Arithmetic → String
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"
  | .div => "div"
  | .sqrt => "sqrt"
  | .fma => "fma"

/-- The number of operands. -/
def arity : Arithmetic → Nat
  | .sqrt => 1
  | .fma => 3
  | _ => 2

/-- The result word of an operation in a direction on operand words, or `none` when the number of
words is not the operation's arity. -/
abbrev Run := Arithmetic → Model.IEEERoundingMode → List Nat → Option Nat

/-- `configured% T` is the `Run` of the configured binary type `T`: it reads each word with
`ExecFloat.Binary.ofNatBits`, calls `ExecFloat.Binary.add x y (mode := m)` or its sibling without
status, and reads the result word with `ExecFloat.Binary.toNatBits`. -/
local macro "configured% " type:term : term =>
  `(fun (operation : Arithmetic) (mode : Model.IEEERoundingMode) (words : List Nat) =>
      let value (word : Nat) : $type := ExecFloat.Binary.ofNatBits word
      let word (result : $type) : Nat := ExecFloat.Binary.toNatBits result
      match operation, words with
      | .add, [x, y] => some (word (ExecFloat.Binary.add (value x) (value y) (mode := mode)))
      | .sub, [x, y] => some (word (ExecFloat.Binary.sub (value x) (value y) (mode := mode)))
      | .mul, [x, y] => some (word (ExecFloat.Binary.mul (value x) (value y) (mode := mode)))
      | .div, [x, y] => some (word (ExecFloat.Binary.div (value x) (value y) (mode := mode)))
      | .sqrt, [x] => some (word (ExecFloat.Binary.sqrt (value x) (mode := mode)))
      | .fma, [x, y, z] =>
          some (word (ExecFloat.Binary.fma (value x) (value y) (value z) (mode := mode)))
      | _, _ => none)

/-- `Binary16` arithmetic without status. -/
def binary16 : Run := configured% Binary16

/-- `Binary32` arithmetic without status. -/
def binary32 : Run := configured% Binary32

/-- `Binary64` arithmetic without status. -/
def binary64 : Run := configured% Binary64

set_option maxHeartbeats 1000000 in
-- The compiler specializes the two-limb kernels and the bounded model path of all six operations
-- to this layout, which takes several times the default heartbeats.
/-- `Binary128` arithmetic without status. -/
def binary128 : Run := configured% Binary128

/-- The arithmetic without status of the standard configured type whose layout is `format`
(`Binary16`, `Binary32`, `Binary64` or `Binary128`), and `none` for every other format. -/
def configured? (format : FloatFormat) : Option Run :=
  if format.encoding = .ieee ∧
      format.exponentBias = FloatFormat.Encoding.ieee.defaultBias format.expWidth then
    match format.expWidth, format.fracWidth with
    | 5, 10 => some binary16
    | 8, 23 => some binary32
    | 11, 52 => some binary64
    | 15, 112 => some binary128
    | _, _ => none
  else
    none

end Arithmetic

end FloatLibTests.Oracle
