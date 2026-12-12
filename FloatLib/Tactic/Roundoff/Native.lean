/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.IEEE754.Native.Compare
public import FloatLib.Floats.Formats.IEEE754.Native.Roundoff -- shake: keep (public reexport)
public meta import FloatLib.Tactic.Roundoff.Extension

/-!
# Native carrier registration for roundoff

The native arithmetic rules remain beside the IEEE754 native proofs. This module registers
imports of stored `Float32` and `Float` values into their matching configured formats, so the
roundoff analyzer can follow a native computation through its exact word import. It also
registers Lean's comparisons of native values, `<`, `≤`, `==` and their decisions, each with the
law of `Native.Compare` that it is the comparison of the imports, so that index data may compare
stored native values as it compares configured ones.
-/

public meta section

namespace FloatLib.Floats.Formats.BinaryInterchange.Roundoff

open Lean

/-- Lean's native floats for `roundoff`: `ExecFloat.Binary.ofFloat32` into binary32 and
`ExecFloat.Binary.ofFloat` into binary64 move the word of a native value, so the import of a
stored native value is a stored value, and a native computation is analyzed through its import.
An import into another format rounds and is not registered.

Lean's `<`, `≤` and `==` on native values are the comparisons of the imports, for every input, so
index data may use them and their decisions, and the structural `DecidableEq`: a count of tests of
stored native values, such as the number of entries equal to the largest, is index data. -/
def nativeFloats : Extension where
  imports := #[
    { head := ``ExecFloat.Binary.ofFloat32, arity := 4, value := 2, target := ``Binary32 },
    { head := ``ExecFloat.Binary.ofFloat, arity := 4, value := 2, target := ``Binary64 }]
  orders := #[
    { dictionary := ``instLTFloat32, law := some ``ExecFloat.Binary.ofFloat32_lt_iff },
    { dictionary := ``instLEFloat32, law := some ``ExecFloat.Binary.ofFloat32_le_iff },
    { dictionary := ``instBEqFloat32, law := some ``ExecFloat.Binary.ofFloat32_beq },
    { dictionary := ``Float32.decLt }, { dictionary := ``Float32.decLe },
    { dictionary := ``instDecidableEqFloat32 },
    { dictionary := ``instLTFloat, law := some ``ExecFloat.Binary.ofFloat_lt_iff },
    { dictionary := ``instLEFloat, law := some ``ExecFloat.Binary.ofFloat_le_iff },
    { dictionary := ``instBEqFloat, law := some ``ExecFloat.Binary.ofFloat_beq },
    { dictionary := ``Float.decLt }, { dictionary := ``Float.decLe },
    { dictionary := ``instDecidableEqFloat }]

attribute [roundoff_extension] nativeFloats

end FloatLib.Floats.Formats.BinaryInterchange.Roundoff
