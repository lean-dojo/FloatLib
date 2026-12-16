/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module


public import FloatLib.Floats.Formats.IEEE754.Native.AddSub
public import FloatLib.Floats.Formats.IEEE754.Native.Integer -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.IEEE754.Native.Literal
public import FloatLib.Floats.Formats.IEEE754.Native.MulDiv
public import FloatLib.Floats.Formats.IEEE754.Native.Operations
public import FloatLib.Floats.Formats.IEEE754.Native.Sqrt
public import FloatLib.Tactic.NativeRule
public import FloatLib.Tactic.Roundoff.Extension
import FloatLib.Floats.Formats.IEEE754.Native.Width

/-!
# `roundoff` rules for Lean's native floats

`roundoff` reads a computation in Lean's `Float32` or `Float` through its import into binary32 or
binary64: the observation is `ExecFloat.Binary.toReal (ExecFloat.Binary.ofFloat32 value)`, with
`ofFloat` for `Float`. This module supplies the rules that move the imports through native
operations.
`FloatLib.Tactic.Roundoff.Native` registers the two imports (`Extension.imports`).
`FloatLib.Tactic.Roundoff` imports both, so these rules come with the tactic and stay
outside `import FloatLib`.

* An input of a native type is a stored value: its import is exact data, and its finiteness is a
  condition on the input (`isFinite_ofFloat32`: the native finiteness test).
* Addition, multiplication and division agree with the configured operations on every native
  input (`ofFloat32_add`, `ofFloat32_mul`, `ofFloat32_div` and their `ofFloat` counterparts).
  Subtraction can change the sign of a NaN, so word agreement on arbitrary inputs needs
  result canonicalization. For finite imports none of these operations needs that correction.
  The `roundoff` rules (`toReal_ofFloat32_add` and its siblings) use finite imports to pass to
  the real value, then apply the rounding bound of the configured operation.
* The import of a native absolute value, `minimum`, `maximum`, `minimumNumber` or
  `maximumNumber` is the configured operation on the imports, for every input
  (`ofFloat32_abs`, `ofFloat32_minimum` and their siblings). The roundoff rules use the real
  values of those equalities. The `min` and `max` of the native types are `minimum` and
  `maximum`. Native fused multiply-add agrees with the configured operation on every input
  (`ofFloat32_fma` and `ofFloat_fma`). The `roundoff` rule uses finite imports to transfer the
  real value (`toReal_ofFloat32_fma`).
* The import of a native square root has the real value and the finiteness of the configured
  square root of the import, for every input (`toReal_ofFloat32_sqrt`).
* The import of a native negation is the negation of the import (`toReal_ofFloat32_neg`), and a
  native numeral or conversion of an integer is the conversion of that number (`ofFloat32_ofNat`,
  `ofFloat32_ofInt`), which `roundoff` reads as a nearest-even conversion. A scientific literal
  such as `0.5` is the configured literal, the decimal rounded once (`ofFloat32_ofScientific`).
* A binary32 value exported with `toFloat32` and imported again keeps its real value and its
  finiteness (`toReal_ofFloat32_toFloat32`), and likewise binary64 through `Float`.

What these rules rest on, as `TRUST.md` states it: the theorems equate Lean definitions, namely
Lean's logical model of `Float32` and `Float` and FloatLib's arithmetic. That the compiled code
and the host follow that model is trusted, not proved. The elementary functions of the native
types are host library calls with no rounding guarantee, so they have no rule here and `roundoff`
refuses them.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model

/-- For an IEEE descriptor, canonicalizing the NaN of a word keeps its finiteness. -/
theorem isFinite_canonicalizeModel {fmt : FloatFormat} (hfmt : fmt.isIEEE = true)
    (x : Model fmt) : isFinite (canonicalizeModel x) = isFinite x := by
  rw [← isFinite_toModel hfmt, ← isFinite_toModel hfmt, toModel_canonicalizeModel]

/-- For an IEEE descriptor, canonicalizing the NaN of a word keeps its real value. -/
theorem toReal_canonicalizeModel {fmt : FloatFormat} (hfmt : fmt.isIEEE = true)
    (x : Model fmt) : toReal (canonicalizeModel x) = toReal x := by
  rw [toReal_eq, toReal_eq, toDyadic?_ieee_eq_model fmt hfmt, toDyadic?_ieee_eq_model fmt hfmt,
    toModel_canonicalizeModel]

end FloatLib.Floats.Formats.BinaryInterchange.Model

namespace FloatLib.Floats.ExecFloat.Binary

open Formats.BinaryInterchange

native_width_pair
  /-- The import of a native binary32 value is finite exactly when Lean's test says the value is. -/
  isFinite_ofFloat32 and
  /-- The import of a native binary64 value is finite exactly when Lean's test says the value is. -/
  isFinite_ofFloat where
theorem nativeLaw (x : NativeFloat) : isFinite (ofNativeFloat x : ConfiguredBinary) = x.isFinite :=
  (Model.isFinite_toModel (fmt := FloatFormat.nativeFormat) (by decide)
    (Model.ofNativeFloatModel x.toModel)).symm

/- These eight direct calls preserve the binder names of the registered rules. Nesting them in
a width macro changes the scope printed into the names by `native_rule`. -/
native_rule ofFloat32_add : ofFloat32 Float32 into Binary32, HAdd.hAdd :=
  ofFloat32_add_of_isFinite by isFinite_ofFloat32
native_rule ofFloat32_sub : ofFloat32 Float32 into Binary32, HSub.hSub :=
  ofFloat32_sub_of_isFinite by isFinite_ofFloat32
native_rule ofFloat32_mul : ofFloat32 Float32 into Binary32, HMul.hMul :=
  ofFloat32_mul_of_isFinite by isFinite_ofFloat32
native_rule ofFloat32_div : ofFloat32 Float32 into Binary32, HDiv.hDiv :=
  ofFloat32_div_of_isFinite by isFinite_ofFloat32
native_rule ofFloat_add : ofFloat Float into Binary64, HAdd.hAdd :=
  ofFloat_add_of_isFinite by isFinite_ofFloat
native_rule ofFloat_sub : ofFloat Float into Binary64, HSub.hSub :=
  ofFloat_sub_of_isFinite by isFinite_ofFloat
native_rule ofFloat_mul : ofFloat Float into Binary64, HMul.hMul :=
  ofFloat_mul_of_isFinite by isFinite_ofFloat
native_rule ofFloat_div : ofFloat Float into Binary64, HDiv.hDiv :=
  ofFloat_div_of_isFinite by isFinite_ofFloat

set_option hygiene false in
/--
`native_rules op (x y)` is `native_rule` for both native carriers and an operation with one
name on them and on the configured types: the rules of `Float32.op` through `ofFloat32_op`, and
of `Float.op` through `ofFloat_op`, for every input. With `finite` after the operands the
agreements are `ofFloat32_op_of_isFinite` and `ofFloat_op_of_isFinite`, for finite imports.
-/
local macro "native_rules " op:ident " (" args:ident* ")" finite:(&" finite")? : command => do
  let commands ← FloatLib.Floats.nativeRuleWidths.mapM fun (carrier, conversion, target) => do
    let name := Lean.mkIdent (Lean.Name.mkSimple s!"{conversion}_{op.getId}")
    let native := Lean.mkIdent (carrier ++ op.getId)
    let carrier := Lean.mkIdent carrier
    let target := Lean.mkIdent target
    let convert := Lean.mkIdent (Lean.Name.mkSimple conversion)
    if finite.isSome then
      let agreement := Lean.mkIdent (Lean.Name.mkSimple s!"{conversion}_{op.getId}_of_isFinite")
      let finiteness := Lean.mkIdent (Lean.Name.mkSimple s!"isFinite_{conversion}")
      `(native_rule $name : $convert $carrier into $target, $native ↦ $op ($args*) :=
        $agreement by $finiteness)
    else
      `(native_rule $name : $convert $carrier into $target, $native ↦ $op ($args*) := $name)
  return ⟨Lean.mkNullNode commands⟩

native_rules abs (x)
native_rules minimum (x y)
native_rules maximum (x y)
native_rules minimumNumber (x y)
native_rules maximumNumber (x y)
native_rules fma (x y z) finite

native_width_pair
  /-- The import of a native binary32 square root has the real value of the configured square root
of the import, for every input. -/
  toReal_ofFloat32_sqrt and
  /-- The import of a native binary64 square root has the real value of the configured square root
of the import, for every input. -/
  toReal_ofFloat_sqrt where
@[roundoff_rule] theorem nativeLaw (x : NativeFloat) :
    toReal (ofNativeFloat x.sqrt : ConfiguredBinary) =
      toReal (ExecFloat.sqrt (ofNativeFloat x : ConfiguredBinary)) := by
  unfold toReal
  rw [toModel_ofNativeFloat_sqrt, toModel_execFloat_sqrt,
    Model.toReal_canonicalizeModel (by decide)]

native_width_pair
  /-- The import of a native binary32 square root is finite when the configured square root of the
import is. -/
  isFinite_ofFloat32_sqrt and
  /-- The import of a native binary64 square root is finite when the configured square root of the
import is. -/
  isFinite_ofFloat_sqrt where
@[roundoff_rule] theorem nativeLaw {x : NativeFloat}
    (hresult : isFinite (ExecFloat.sqrt (ofNativeFloat x : ConfiguredBinary)) = true) :
    isFinite (ofNativeFloat x.sqrt : ConfiguredBinary) = true := by
  unfold isFinite at hresult ⊢
  rwa [toModel_ofNativeFloat_sqrt, Model.isFinite_canonicalizeModel (by decide),
    ← toModel_execFloat_sqrt]

native_width_pair
  /-- Native binary32 negation agrees with FloatLib's negation through the import adapter, for
every input. Canonicalization discards only NaN signs and payloads. -/
  toModel_ofFloat32_neg and
  /-- Native binary64 negation agrees with FloatLib's negation through the import adapter, for
every input, after canonicalizing the result word. -/
  toModel_ofFloat_neg where
theorem nativeLaw (x : NativeFloat) :
    toModel (ofNativeFloat (-x) : ConfiguredBinary) =
      Model.canonicalizeModel (Model.neg (toModel (ofNativeFloat x : ConfiguredBinary))) := by
  rw [toModel_ofNativeFloat, toModel_ofNativeFloat]
  change Model.ofNativeFloatModel (NativeFloat.Model.neg x.toModel) = _
  rw [NativeFloat.Model.neg, Model.ofNativeFloatModel_pack]
  have h := congrArg (Model.ofModel FloatFormat.nativeFormat) (Model.toModel_neg
    (fmt := FloatFormat.nativeFormat) (by decide) (Model.ofNativeFloatModel x.toModel))
  rw [Model.toModel_ofNativeFloatModel] at h
  exact h.symm

native_width_pair
  /-- The import of a native binary32 negation has the real value of the negated import. -/
  toReal_ofFloat32_neg and
  /-- The import of a native binary64 negation has the real value of the negated import. -/
  toReal_ofFloat_neg where
@[roundoff_rule] theorem nativeLaw (x : NativeFloat) :
    toReal (ofNativeFloat (-x) : ConfiguredBinary) =
      toReal (-(ofNativeFloat x : ConfiguredBinary)) := by
  unfold toReal
  rw [toModel_ofNativeFloat_neg, toModel_neg, Model.toReal_canonicalizeModel (by decide)]

native_width_pair
  /-- The import of a native binary32 negation is finite when the import is. -/
  isFinite_ofFloat32_neg and
  /-- The import of a native binary64 negation is finite when the import is. -/
  isFinite_ofFloat_neg where
@[roundoff_rule] theorem nativeLaw {x : NativeFloat}
    (hx : isFinite (ofNativeFloat x : ConfiguredBinary) = true) :
    isFinite (ofNativeFloat (-x) : ConfiguredBinary) = true := by
  rw [← isFinite_neg] at hx
  unfold isFinite at hx ⊢
  rwa [toModel_ofNativeFloat_neg, Model.isFinite_canonicalizeModel (by decide), ← toModel_neg]

native_width_pair
  /-- Importing `Float32.ofNat n` gives the nearest-even conversion of `n`. -/
  ofFloat32_ofNat and
  /-- Importing `Float.ofNat n` gives the nearest-even conversion of `n`. -/
  ofFloat_ofNat where
theorem nativeLaw (n : Nat) :
    (ofNativeFloat (NativeFloat.ofNat n) : ConfiguredBinary) = ofRat (n : ℚ) := by
  apply Configured.Family.toModel_injective
  change toModel (ofNativeFloat (NativeFloat.ofNat n) : ConfiguredBinary) =
    toModel (ofRat (n : ℚ) : ConfiguredBinary)
  rw [toModel_ofNativeFloat_ofNat, toModel_ofRat]
  change _ = Model.roundRat FloatFormat.nativeFormat (decide ((n : ℚ).num < 0)) (n : ℚ).num.natAbs
    (n : ℚ).den
  simp [show ¬((n : ℤ) < 0) from not_lt.mpr (Int.natCast_nonneg n)]

native_width_pair
  /-- The import of a native binary32 numeral has the real value of the converted natural number. -/
  toReal_ofFloat32_ofNat and
  /-- The import of a native binary64 numeral has the real value of the converted natural number. -/
  toReal_ofFloat_ofNat where
@[roundoff_rule] theorem nativeLaw (n : Nat) :
    toReal (ofNativeFloat (NativeFloat.ofNat n) : ConfiguredBinary) =
      toReal (ofRat (n : ℚ) : ConfiguredBinary) :=
  congrArg toReal (ofNativeFloat_ofNat n)

native_width_pair
  /-- The import of a native binary32 numeral is finite when the converted natural number is. -/
  isFinite_ofFloat32_ofNat and
  /-- The import of a native binary64 numeral is finite when the converted natural number is. -/
  isFinite_ofFloat_ofNat where
@[roundoff_rule] theorem nativeLaw {n : Nat}
    (hresult : isFinite (ofRat (n : ℚ) : ConfiguredBinary) = true) :
    isFinite (ofNativeFloat (NativeFloat.ofNat n) : ConfiguredBinary) = true :=
  (congrArg isFinite (ofNativeFloat_ofNat n)).trans hresult

set_option hygiene false in
/--
`native_ofInt_rules` declares, for both native carriers, that the native conversion of an integer
imports as the configured conversion of that integer: `ofFloat32_ofInt` for `Float32.ofInt`
and `ofFloat_ofInt` for `Float.ofInt`, each with its two rules.
-/
local macro "native_ofInt_rules" : command => do
  let commands ← FloatLib.Floats.nativeRuleWidths.mapM fun (carrier, conversion, target) => do
    let agreement := Lean.mkIdent (Lean.Name.mkSimple s!"{conversion}_ofInt")
    let value := Lean.mkIdent (Lean.Name.mkSimple s!"toReal_{conversion}_ofInt")
    let finite := Lean.mkIdent (Lean.Name.mkSimple s!"isFinite_{conversion}_ofInt")
    let model := Lean.mkIdent (Lean.Name.mkSimple s!"toModel_{conversion}_ofInt")
    let native := Lean.mkIdent (carrier ++ `ofInt)
    let target := Lean.mkIdent target
    let convert := Lean.mkIdent (Lean.Name.mkSimple conversion)
    `(/-- Importing the native integer conversion gives the integer rounded to nearest even
      in the configured format, including overflow to infinity. -/
      theorem $agreement (n : Int) : ($convert ($native n) : $target) = ofRat (n : ℚ) := by
        apply Configured.Family.toModel_injective
        change toModel ($convert ($native n) : $target) = toModel (ofRat (n : ℚ) : $target)
        rw [$model:ident, ← Model.ofModel_ofInt_eq_roundDyadic _ (by decide),
          Model.ofModel_ofInt_eq_roundRat _ (by decide), toModel_ofRat]
        change _ = Model.roundRat _ (decide ((n : ℚ).num < 0)) (n : ℚ).num.natAbs (n : ℚ).den
        simp [Numerics.SignedRat.negative_ofRat]
        rfl
      /-- The import of a native conversion of an integer has the real value of the converted
      integer. -/
      @[roundoff_rule] theorem $value (n : Int) :
          toReal ($convert ($native n) : $target) = toReal (ofRat (n : ℚ) : $target) :=
        congrArg toReal ($agreement n)
      /-- The import of a native conversion of an integer is finite when the converted integer
      is. -/
      @[roundoff_rule] theorem $finite {n : Int}
          (hresult : isFinite (ofRat (n : ℚ) : $target) = true) :
          isFinite ($convert ($native n) : $target) = true :=
        (congrArg isFinite ($agreement n)).trans hresult)
  return ⟨Lean.mkNullNode commands⟩

native_ofInt_rules

set_option linter.style.whitespace false in -- it misreads `s!` strings and quotations here
set_option hygiene false in
/--
`native_literal_rules` declares, for both native carriers, the two rules of a scientific
literal: its import has the real value and the finiteness of the configured literal, which is
the decimal rounded once (`ofFloat32_ofScientific`, `ofFloat_ofScientific`).
-/
local macro "native_literal_rules" : command => do
  let commands ← FloatLib.Floats.nativeRuleWidths.mapM fun (carrier, conversion, target) => do
    let agreement := Lean.mkIdent (Lean.Name.mkSimple s!"{conversion}_ofScientific")
    let value := Lean.mkIdent (Lean.Name.mkSimple s!"toReal_{conversion}_ofScientific")
    let finite := Lean.mkIdent (Lean.Name.mkSimple s!"isFinite_{conversion}_ofScientific")
    let native := Lean.mkIdent (carrier ++ `ofScientific)
    let target := Lean.mkIdent target
    let convert := Lean.mkIdent (Lean.Name.mkSimple conversion)
    `(/-- The import of a native scientific literal has the real value of the configured
      literal: the decimal rounded once to nearest even. -/
      @[roundoff_rule] theorem $value (m : Nat) (s : Bool) (e : Nat) :
          toReal ($convert ($native m s e) : $target) =
            toReal (OfScientific.ofScientific m s e : $target) :=
        congrArg toReal ($agreement m s e)
      /-- The import of a native scientific literal is finite when the configured literal
      is. -/
      @[roundoff_rule] theorem $finite {m : Nat} {s : Bool} {e : Nat}
          (hresult : isFinite (OfScientific.ofScientific m s e : $target) = true) :
          isFinite ($convert ($native m s e) : $target) = true :=
        (congrArg isFinite ($agreement m s e)).trans hresult)
  return ⟨Lean.mkNullNode commands⟩

native_literal_rules

native_width_pair
  /-- A round trip of binary32 through `Float32` canonicalizes its NaN and nothing else. -/
  toModel_ofFloat32_toFloat32 and
  /-- A round trip of binary64 through `Float` canonicalizes its NaN and nothing else. -/
  toModel_ofFloat_toFloat where
theorem nativeLaw (value : ConfiguredBinary) :
    toModel (ofNativeFloat (toNativeFloat value) : ConfiguredBinary) =
      Model.canonicalizeModel (toModel value) := by
  rw [toModel_ofNativeFloat, toModel_toNativeFloat_eq, Model.ofNativeFloatModel_toNativeFloatModel]
  rfl

native_width_pair
  /-- A binary32 value exported to `Float32` and imported again keeps its real value. -/
  toReal_ofFloat32_toFloat32 and
  /-- A binary64 value exported to `Float` and imported again keeps its real value. -/
  toReal_ofFloat_toFloat where
@[roundoff_rule] theorem nativeLaw (value : ConfiguredBinary) :
    toReal (ofNativeFloat (toNativeFloat value) : ConfiguredBinary) = toReal value := by
  unfold toReal
  rw [toModel_ofNativeFloat_toNativeFloat, Model.toReal_canonicalizeModel (by decide)]

native_width_pair
  /-- A finite binary32 value exported to `Float32` and imported again is finite. -/
  isFinite_ofFloat32_toFloat32 and
  /-- A finite binary64 value exported to `Float` and imported again is finite. -/
  isFinite_ofFloat_toFloat where
@[roundoff_rule] theorem nativeLaw {value : ConfiguredBinary}
    (hvalue : isFinite value = true) :
    isFinite (ofNativeFloat (toNativeFloat value) : ConfiguredBinary) = true := by
  unfold isFinite at hvalue ⊢
  rwa [toModel_ofNativeFloat_toNativeFloat, Model.isFinite_canonicalizeModel (by decide)]

end FloatLib.Floats.ExecFloat.Binary

end
