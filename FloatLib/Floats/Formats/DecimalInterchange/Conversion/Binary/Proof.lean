/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/
module

public import FloatLib.Floats.Formats.DecimalInterchange.Conversion.Binary.FromProof -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.DecimalInterchange.Conversion.Binary.SpecialProof -- shake: keep (public reexport)

/-!
# Binary and decimal numeric conversion

Import this for numeric conversion between binary and decimal interchange in both directions,
with all of its proofs: the exact rational semantics, decimal cohort selection, binary
nearest-away rounding, special values, and exception flags.
-/
