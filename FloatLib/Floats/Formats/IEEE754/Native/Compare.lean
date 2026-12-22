/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.LeanModel.Compare
public import FloatLib.Floats.Formats.BinaryInterchange.Configured.Instances
public import FloatLib.Floats.Formats.IEEE754.Native.Representation

/-!
# Lean's native comparisons are those of the imported values

A comparison of two native floats and a test of one are read off the words, so they agree with
FloatLib's on the imports for every input, NaNs, infinities and both zeros included:

* `ofFloat32_lt_iff`, `ofFloat32_le_iff`, `ofFloat32_beq`: `<`, `≤` and `==` of two `Float32`
  values are `<`, `≤` and `==` of their binary32 imports;
* `isNaN_ofFloat32`, `isInfinite_ofFloat32`, `isFinite_ofFloat32`: `Float32.isNaN`,
  `Float32.isInf` and `Float32.isFinite` are the tests of the import;
* the same for `Float` and binary64, with `ofFloat` for `ofFloat32`.

One command, `native_comparisons`, states and proves both sets.

For finite values a comparison is then the comparison of the real values of the imports, by
`lt_iff_toReal_lt` and `le_iff_toReal_le` on configured values.

These are equalities between Lean definitions: Lean's logical model of the native types on one
side, FloatLib's arithmetic on the other. That compiled code follows the model is trusted, as
`TRUST.md` states.
-/

@[expose] public section

namespace FloatLib.Floats.ExecFloat.Binary

open Formats.BinaryInterchange

set_option hygiene false in
/--
`native_comparisons carrier conversion target format model` declares, for the native type
`carrier` that `conversion` imports into the configured type `target` of the descriptor `format`,
that Lean's comparisons and tests of native values are those of the imports:
`compare_conversion`, `conversion_lt_iff`, `conversion_le_iff`, `conversion_beq`,
`isNaN_conversion`, `isInfinite_conversion` and `isFinite_conversion`. `model` is the word of a
value of Lean's model.
-/
local macro "native_comparisons " carrier:ident conversion:ident target:ident format:ident
    model:ident : command => do
  let named (text : String) := Lean.mkIdent (Lean.Name.mkSimple text)
  let compare := named s!"compare_{conversion.getId}"
  let lt := named s!"{conversion.getId}_lt_iff"
  let le := named s!"{conversion.getId}_le_iff"
  let beq := named s!"{conversion.getId}_beq"
  let nan := named s!"isNaN_{conversion.getId}"
  let infinite := named s!"isInfinite_{conversion.getId}"
  let finite := named s!"isFinite_{conversion.getId}"
  let read := named s!"toModel_{conversion.getId}"
  let word := Lean.mkIdent (`Model ++ model.getId)
  `(/-- The comparison of two imports is Lean's comparison of the native values. -/
    theorem $compare (x y : $carrier) :
        Model.compare (toModel ($conversion x : $target)) (toModel ($conversion y : $target)) =
          x.toModel.compare y.toModel := by
      rw [$read:ident, $read:ident]
      exact (Model.compare_toModel (fmt := $format) (by decide) ($word x.toModel)
        ($word y.toModel)).symm
    /-- `<` on native values is `<` on their imports, for every input. -/
    theorem $lt (x y : $carrier) : ($conversion x : $target) < $conversion y ↔ x < y := by
      rw [lt_iff_compare_eq_lt, $compare:ident]
      change _ ↔ (x.toModel.unpack.compare y.toModel.unpack == some .lt) = true
      rw [beq_iff_eq]
      rfl
    /-- `≤` on native values is `≤` on their imports, for every input. -/
    theorem $le (x y : $carrier) : ($conversion x : $target) ≤ $conversion y ↔ x ≤ y := by
      rw [le_iff_compare_eq_lt_or_eq, $compare:ident]
      change x.toModel.unpack.compare y.toModel.unpack = some .lt ∨
          x.toModel.unpack.compare y.toModel.unpack = some .eq ↔
        ((x.toModel.unpack.compare y.toModel.unpack).any (·.isLE)) = true
      generalize x.toModel.unpack.compare y.toModel.unpack = order
      rcases order with _ | (_ | _ | _) <;> simp [Ordering.isLE]
    /-- `==` on native values is `==` on their imports, for every input. -/
    theorem $beq (x y : $carrier) :
        (($conversion x : $target) == $conversion y) = (x == y) := by
      change (FloatLib.Floats.ExecFloat.compare ($conversion x : $target) ($conversion y) ==
          some .eq) = (x.toModel.unpack.compare y.toModel.unpack == some .eq)
      rw [compare_eq_compare_toModel, $compare:ident]
      rfl
    /-- The import of a native value is a NaN exactly when Lean's test says the value is. -/
    theorem $nan (x : $carrier) : isNaN ($conversion x : $target) = x.isNaN :=
      (Model.isNaN_toModel (fmt := $format) (by decide) ($word x.toModel)).symm
    /-- The import of a native value is infinite exactly when Lean's test says the value is. -/
    theorem $infinite (x : $carrier) : isInfinite ($conversion x : $target) = x.isInf :=
      (Model.isInf_toModel (fmt := $format) (by decide) ($word x.toModel)).symm
    /-- The import of a native value is finite exactly when Lean's test says the value is. -/
    theorem $finite (x : $carrier) : isFinite ($conversion x : $target) = x.isFinite :=
      (Model.isFinite_toModel (fmt := $format) (by decide) ($word x.toModel)).symm)

native_comparisons Float32 ofFloat32 Binary32 FloatFormat.binary32 ofFloat32Model

native_comparisons Float ofFloat Binary64 FloatFormat.binary64 ofFloatModel

end FloatLib.Floats.ExecFloat.Binary
