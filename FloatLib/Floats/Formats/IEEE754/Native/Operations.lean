/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module


public import FloatLib.Floats.Formats.BinaryInterchange.Configured.Operations.Proof
public import FloatLib.Floats.Formats.IEEE754.Native.Extrema
public import FloatLib.Floats.Formats.IEEE754.Native.CanonicalArithmetic

import FloatLib.Floats.Formats.BinaryInterchange.Configured.Rounding.Proof
import FloatLib.Floats.Formats.IEEE754.Native.Width

/-!
# Importing native arithmetic and extrema

Lean defines arithmetic and extrema for `Float32` and `Float` through its logical model. The
following laws compare the logical operations with FloatLib's configured binary32 and binary64:

* `ofFloat32_abs`, `ofFloat32_minimum`, `ofFloat32_maximum`, `ofFloat32_minimumNumber`,
  `ofFloat32_maximumNumber`: the import of the native result is the configured operation on the
  imports, bit for bit and for every input, NaNs, infinities and both zeros included. The `min`
  and `max` of the native types are `minimum` and `maximum`.
* `ofFloat32_add`, `ofFloat32_mul`, `ofFloat32_div`, `ofFloat32_fma`, `ofFloat32_sqrt`: no
  finiteness premise. This includes invalid operations, overflow, and signed zeros.
* `toModel_ofFloat32_sub`: subtraction agrees after canonicalizing the result word. Negating
  a NaN subtrahend can set its sign bit; Lean's model drops that bit.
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
operation with the packed operation of Lean's model on canonical words. Addition, multiplication
and division use the overloaded operators on each side.
-/
local macro doc:docComment "native_agreement " op:ident " (" args:ident* ")"
    " := " law:ident : command => do
  let rows : Array (Lean.Name × String × Lean.Name) :=
    #[(`Float32, "ofFloat32", `Binary32), (`Float, "ofFloat", `Binary64)]
  let commands ← rows.mapM fun (carrier, conversion, target) => do
    let (callName, codecName) := match op.getId with
      | `add => (``HAdd.hAdd, "toModel_hAdd")
      | `mul => (``HMul.hMul, "toModel_hMul")
      | `div => (``HDiv.hDiv, "toModel_hDiv")
      | name => (name, s!"toModel_{name}")
    let call := Lean.mkIdent callName
    let native := if callName == op.getId then Lean.mkIdent (carrier ++ op.getId) else call
    let codec := Lean.mkIdent (Lean.Name.mkSimple codecName)
    let carrier := Lean.mkIdent carrier
    let target := Lean.mkIdent target
    let convert := Lean.mkIdent (Lean.Name.mkSimple conversion)
    let imports ← args.mapM fun arg => `(($convert $arg : $target))
    let name := Lean.mkIdent (Lean.Name.mkSimple s!"{conversion}_{op.getId}")
    let canonical := Lean.mkIdent (Lean.Name.mkSimple s!"isModelCanonical_{conversion}")
    let facts ← args.mapM fun arg => `(($canonical $arg))
    `($doc:docComment
      theorem $name ($args* : $carrier) :
          ($convert ($native $args*) : $target) = $call $imports* := by
        apply Configured.Family.toModel_injective
        change toModel ($convert ($native $args*) : $target) = toModel ($call $imports* : $target)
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

/-- Import commutes with native addition, including NaNs, infinities and signed zeros. -/
native_agreement add (x y) := Model.add_eq_ofModel_add

native_width_pair
  /-- For every `Float32` pair the imported difference is the canonicalized binary32 difference
  of the imported operands. -/
  toModel_ofFloat32_sub and
  /-- For every `Float` pair the imported difference is the canonicalized binary64 difference
  of the imported operands. -/
  toModel_ofFloat_sub where
theorem nativeLaw (x y : NativeFloat) :
    toModel (ofNativeFloat (x - y) : ConfiguredBinary) =
      Model.canonicalizeModel (Model.sub (toModel (ofNativeFloat x : ConfiguredBinary))
        (toModel (ofNativeFloat y : ConfiguredBinary))) := by
  rw [toModel_ofNativeFloat, toModel_ofNativeFloat, toModel_ofNativeFloat]
  change Model.ofNativeFloatModel (NativeFloat.Model.sub x.toModel y.toModel) = _
  rw [NativeFloat.Model.sub, Model.ofNativeFloatModel_pack]
  have h := Model.canonicalizeModel_sub_eq_model (fmt := FloatFormat.nativeFormat) (by decide)
    (Model.ofNativeFloatModel x.toModel) (Model.ofNativeFloatModel y.toModel)
  rw [Model.toModel_ofNativeFloatModel, Model.toModel_ofNativeFloatModel] at h
  exact h.symm

/-- Import commutes with native multiplication, including invalid products. -/
native_agreement mul (x y) := Model.mul_eq_ofModel_mul

/-- Import commutes with native division, including zero denominators. -/
native_agreement div (x y) := Model.div_eq_ofModel_div

/-- Import commutes with native square root, including negative zero, infinities and NaNs. -/
native_agreement sqrt (x) := Model.sqrt_eq_ofModel_sqrt

/-- Import commutes with native fused multiply-add, without a finite-input premise. -/
native_agreement fma (x y z) := Model.fma_eq_ofModel_fma

native_width_pair
  /-- Import commutes with binary32 fused multiply-add on finite inputs. `ofFloat32_fma` gives
  the same agreement without the finiteness hypotheses. -/
  ofFloat32_fma_of_isFinite and
  /-- Import commutes with binary64 fused multiply-add on finite inputs. `ofFloat_fma` gives
  the same agreement without the finiteness hypotheses. -/
  ofFloat_fma_of_isFinite where
theorem nativeLaw (x y z : NativeFloat) (hx : x.isFinite = true)
    (hy : y.isFinite = true) (hz : z.isFinite = true) :
    (ofNativeFloat (NativeFloat.fma x y z) : ConfiguredBinary) =
      fma (ofNativeFloat x : ConfiguredBinary) (ofNativeFloat y : ConfiguredBinary)
        (ofNativeFloat z : ConfiguredBinary) := by
  apply Configured.Family.toModel_injective
  change toModel (ofNativeFloat (NativeFloat.fma x y z) : ConfiguredBinary) =
    toModel (fma (ofNativeFloat x : ConfiguredBinary) (ofNativeFloat y : ConfiguredBinary)
      (ofNativeFloat z : ConfiguredBinary))
  rw [toModel_fma]
  exact (Model.fma_eq_ofModel_fma_of_isFinite (by decide) _ _ _
    (isFinite_toModel_ofNativeFloatModel hx) (isFinite_toModel_ofNativeFloatModel hy)
    (isFinite_toModel_ofNativeFloatModel hz)).symm

end FloatLib.Floats.ExecFloat.Binary
