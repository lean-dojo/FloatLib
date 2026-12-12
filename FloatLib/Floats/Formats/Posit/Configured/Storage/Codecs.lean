/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Executable.ModelCodec
public import FloatLib.Floats.Formats.Posit.Configured.Storage.Code.Proof

/-!
# Storage codecs for configured posits

All storage plans share the canonical `Code` conversion pair. The canonical record projects to
those functions even for an unknown plan. `codecForPlan` first matches on the plan, then
constructs the record with that branch's known plan constructor.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.Posit.Configured

/--
The canonical lossless codec for one statically known storage plan.

Keeping the record construction in one place avoids duplicating conversion code and inverse
proofs across the primitive, pair, and wide carriers.
-/
abbrev canonicalCodec (format : Format) (plan : StoragePlan format) :
    FloatLib.Floats.ExecFloat.ModelCodec plan (Model format) (Code plan) where
  toModel := Code.toModel (plan := plan)
  ofModel := Code.ofModel (plan := plan)
  toModel_ofModel := Code.toModel_ofModel (plan := plan)
  ofModel_toModel := Code.ofModel_toModel (plan := plan)

/--
The lossless codec selected by an arbitrary static storage plan.

Each branch passes its known plan constructor to the generic codec. The carrier depends on this
plan, so this moves the choice of carrier outside the codec's conversion functions: each word
branch knows its primitive width instead of converting an abstract `Code plan`.
-/
abbrev codecForPlan (format : Format) (plan : StoragePlan format) :
    FloatLib.Floats.ExecFloat.ModelCodec plan (Model format) (Code plan) :=
  match plan with
  | .byte width_le => canonicalCodec format (.byte width_le)
  | .word16 width_le => canonicalCodec format (.word16 width_le)
  | .word32 width_le => canonicalCodec format (.word32 width_le)
  | .word64 width_le => canonicalCodec format (.word64 width_le)
  | .pair width_le => canonicalCodec format (.pair width_le)
  | .wide => canonicalCodec format .wide

attribute [instance] codecForPlan

end FloatLib.Floats.Formats.Posit.Configured
