/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Configured.Storage.Code.Proof
public import FloatLib.Numerics.Executable.ModelCodec

/-!
# Storage codecs for configured binary formats

Every storage plan uses the same canonical `Code` conversion pair. `codecForPlan` matches on
the plan before constructing the record. The canonical record, by contrast, projects to the
conversions even when the plan is a variable.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Configured

/--
The canonical lossless codec for one statically known storage plan.

Keeping the record construction in one place avoids duplicating conversion code and inverse
proofs across the primitive carriers.
-/
abbrev canonicalCodec (format : FloatFormat) (plan : StoragePlan format) :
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
abbrev codecForPlan (format : FloatFormat) (plan : StoragePlan format) :
    FloatLib.Floats.ExecFloat.ModelCodec plan (Model format) (Code plan) :=
  match plan with
  | .byte width_le => canonicalCodec format (.byte width_le)
  | .word16 width_le => canonicalCodec format (.word16 width_le)
  | .word32 width_le => canonicalCodec format (.word32 width_le)
  | .word64 width_le => canonicalCodec format (.word64 width_le)
  | .pair width_gt width_le => canonicalCodec format (.pair width_gt width_le)
  | .wide => canonicalCodec format .wide
  | .limbs width_gt => canonicalCodec format (.limbs width_gt)

attribute [instance] codecForPlan

end FloatLib.Floats.Formats.BinaryInterchange.Configured
