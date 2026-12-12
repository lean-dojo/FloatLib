/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Executable.ModelCodec
public import FloatLib.Floats.Formats.Posit.Configured.Storage.Core

/-!
# Configured posit-family runtime conversion

A configured posit `ExecFloat` value and its exact-width proof model are two forms of one number,
and the storage codec converts between them. The type `Family format code plan` fixes both
the carrier `code` and the storage plan; its codec relates that carrier to `Model format`.
`liftUnary`, `liftBinary` and `liftTernary` decode the operands, apply the model operation,
and encode its result with the same codec.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.Posit.Configured

namespace Family

variable {format : Format} {plan : StoragePlan format} {code : Type}
    [codec : FloatLib.Floats.ExecFloat.ModelCodec plan (Model format) code]

/-- Decode a configured executable posit into the exact-width model. -/
@[always_inline, inline] def toModel
    (value : FloatLib.Floats.ExecFloat (Family format code plan)) : Model format :=
  FloatLib.Floats.ExecFloat.ModelCodec.decode (plan := plan) value

/-- Pack an exact-width model value into configured posit storage. -/
@[always_inline, inline] def ofModel
    (value : Model format) : FloatLib.Floats.ExecFloat (Family format code plan) :=
  FloatLib.Floats.ExecFloat.ModelCodec.encode
    (F := Family format code plan) (plan := plan) value

/-- Transport a unary operation on the posit model through this family's storage codec. -/
abbrev liftUnary :=
  FloatLib.Floats.ExecFloat.ModelCodec.liftUnary (F := Family format code plan)
    (Model := Model format) (plan := plan)

/-- Transport a binary operation on the posit model through this family's storage codec. -/
abbrev liftBinary :=
  FloatLib.Floats.ExecFloat.ModelCodec.liftBinary (F := Family format code plan)
    (Model := Model format) (plan := plan)

/-- Transport a ternary operation on the posit model through this family's storage codec. -/
abbrev liftTernary :=
  FloatLib.Floats.ExecFloat.ModelCodec.liftTernary (F := Family format code plan)
    (Model := Model format) (plan := plan)

end Family

end FloatLib.Floats.Formats.Posit.Configured
