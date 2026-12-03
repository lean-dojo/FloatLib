/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Configured.Operations.Proof
public import FloatLib.Floats.Formats.IEEE754.Native.Extrema
public import FloatLib.Floats.Formats.IEEE754.Native.Fma

import FloatLib.Floats.Formats.BinaryInterchange.Configured.Rounding.Proof

/-!
# Lean's native absolute value, extrema and fused multiply-add are those of the imports

Lean defines `Float32.abs`, the four extrema `Float32.minimum`, `Float32.maximum`,
`Float32.minimumNumber` and `Float32.maximumNumber`, and `Float32.fma` through its logical model,
and likewise for `Float`. Through the import adapters these are FloatLib's operations on binary32
and binary64:

* `ofFloat32_abs`, `ofFloat32_minimum`, `ofFloat32_maximum`, `ofFloat32_minimumNumber`,
  `ofFloat32_maximumNumber`: the import of the native result is the configured operation on the
  imports, bit for bit and for every input, NaNs, infinities and both zeros included. The `min`
  and `max` of the native types are `minimum` and `maximum`.
* `ofFloat32_fma_of_isFinite`: the import of the native fused multiply-add is the configured one
  on the imports, for finite inputs. The result may be a zero of either sign or an infinity.
* The same for `Float` and binary64, with `ofFloat` for `ofFloat32`.

The statements for every input rest on the canonical NaN of an import: FloatLib quiets the NaN
operand it selects, which changes nothing there.

These are equalities between Lean definitions: Lean's logical model of the native types on one
side, FloatLib's arithmetic on the other. That compiled code follows the model is trusted, as
`TRUST.md` states.
-/

@[expose] public section

namespace FloatLib.Floats.ExecFloat.Binary

open Formats.BinaryInterchange

set_option hygiene false in
/--
`native_agreement op (x y) := law`, after a docstring, declares for the two native carriers that
the native operation `op` is the configured `op` on the imports: `ofFloat32_op` for `Float32`
and binary32, and `ofFloat_op` for `Float` and binary64. `law` is the equation of the model
operation with the packed operation of Lean's model on canonical words. With `finite` after the
operands, `law` asks for finite operands instead, and the theorems are `ofFloat32_op_of_isFinite`
and `ofFloat_op_of_isFinite`, with the native finiteness tests as premises.
-/
local macro doc:docComment "native_agreement " op:ident " (" args:ident* ")"
    finite:(&" finite")? " := " law:ident : command => do
  let rows : Array (Lean.Name × String × Lean.Name) :=
    #[(`Float32, "ofFloat32", `Binary32), (`Float, "ofFloat", `Binary64)]
  let commands ← rows.mapM fun (carrier, conversion, target) => do
    let native := Lean.mkIdent (carrier ++ op.getId)
    let codec := Lean.mkIdent (Lean.Name.mkSimple s!"toModel_{op.getId}")
    let carrier := Lean.mkIdent carrier
    let target := Lean.mkIdent target
    let convert := Lean.mkIdent (Lean.Name.mkSimple conversion)
    let imports ← args.mapM fun arg => `(($convert $arg : $target))
    if finite.isSome then
      let name := Lean.mkIdent (Lean.Name.mkSimple s!"{conversion}_{op.getId}_of_isFinite")
      let finiteness := Lean.mkIdent (Lean.Name.mkSimple s!"isFinite_toModel_{conversion}Model")
      let premises := args.map fun arg => Lean.mkIdent (Lean.Name.mkSimple s!"h{arg.getId}")
      let binders ← (args.zip premises).mapM fun (arg, premise) =>
        `(bracketedBinder| ($premise : ($arg).isFinite = true))
      let facts ← premises.mapM fun premise => `(($finiteness $premise))
      let holes ← args.mapM fun _ => `(_)
      `($doc:docComment
        theorem $name ($args* : $carrier) $binders* :
            ($convert ($native $args*) : $target) = $op $imports* := by
          apply Configured.Family.toModel_injective
          change toModel ($convert ($native $args*) : $target) = toModel ($op $imports* : $target)
          rw [$codec:ident]
          exact ($law (by decide) $holes* $facts*).symm)
    else
      let name := Lean.mkIdent (Lean.Name.mkSimple s!"{conversion}_{op.getId}")
      let canonical := Lean.mkIdent (Lean.Name.mkSimple s!"isModelCanonical_{conversion}")
      let facts ← args.mapM fun arg => `(($canonical $arg))
      `($doc:docComment
        theorem $name ($args* : $carrier) :
            ($convert ($native $args*) : $target) = $op $imports* := by
          apply Configured.Family.toModel_injective
          change toModel ($convert ($native $args*) : $target) = toModel ($op $imports* : $target)
          rw [$codec:ident]
          exact ($law (by decide) $facts*).symm)
  return ⟨Lean.mkNullNode commands⟩

/-- The import of a native absolute value is the absolute value of the import, for every input:
a NaN stays the canonical NaN. -/
native_agreement abs (x) := Model.abs_eq_ofModel_abs

/-- The import of a native `minimum` is the `minimum` of the imports, for every input: a NaN for
a NaN operand, `-0` for the two zeros. -/
native_agreement minimum (x y) := Model.minimum_eq_ofModel_minimum

/-- The import of a native `maximum` is the `maximum` of the imports, for every input: a NaN for
a NaN operand, `+0` for the two zeros. -/
native_agreement maximum (x y) := Model.maximum_eq_ofModel_maximum

/-- The import of a native `minimumNumber` is the `minimumNumber` of the imports, for every
input: the number for one NaN operand. -/
native_agreement minimumNumber (x y) := Model.minimumNumber_eq_ofModel_minimumNumber

/-- The import of a native `maximumNumber` is the `maximumNumber` of the imports, for every
input: the number for one NaN operand. -/
native_agreement maximumNumber (x y) := Model.maximumNumber_eq_ofModel_maximumNumber

/-- The import of a native fused multiply-add of finite values is the fused multiply-add of the
imports: the exact `x * y + z` rounded once, to a zero of either sign or to an infinity too. -/
native_agreement fma (x y z) finite := Model.fma_eq_ofModel_fma_of_isFinite

end FloatLib.Floats.ExecFloat.Binary
