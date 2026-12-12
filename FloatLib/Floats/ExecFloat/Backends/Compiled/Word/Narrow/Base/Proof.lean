/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.ExecFloat.Backends.Compiled.Word.Narrow.Base.Runtime

/-!
# Correctness of native binary32 storage operations

Storage conversions to and from `UInt32` are mutual inverses, and native sign-bit negation agrees
with the generic binary32 model. `Base.Runtime` can be imported without these proofs.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model.NativeBinary32

/-- Word negation is the model sign flip. -/
@[simp] theorem negate_eq (x : Value) :
    negate x = Model.neg x :=
  (Model.neg_eq_toggleSign_of_supportsSignedZero x (by decide)).symm

/-- Repacking the stored word returns the value. -/
@[simp] theorem ofUInt32_toUInt32 (x : Value) :
    ofUInt32 (toUInt32 x) = x :=
  Model.ofBits_toBits x

/-- Unpacking a freshly packed word returns the word. -/
@[simp] theorem toUInt32_ofUInt32 (bits : UInt32) :
    toUInt32 (ofUInt32 bits) = bits :=
  rfl

end FloatLib.Floats.Formats.BinaryInterchange.Model.NativeBinary32
