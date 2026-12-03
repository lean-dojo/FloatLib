/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Configured
public import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog
public import FloatLib.Floats.Formats.IEEE754.Native.Operations

/-!
# Lean's absolute value, extrema and fused multiply-add are FloatLib's

Lean's logical model of its native floats takes the absolute value, the four extrema of
IEEE 754-2019 §9.6 and the fused multiply-add on unpacked values. These cases apply the bridges
of `Arithmetic.LeanModel.Extrema`, `IEEE754.Native.Extrema`, `IEEE754.Native.Fma` and
`IEEE754.Native.Operations` to symbolic operands and to explicit words that the kernel checks:
the two zeros, a NaN operand, infinities, a cancellation and an overflow.

The first section is the boundary of the word-level statements: on a NaN with a payload,
FloatLib keeps the payload and Lean's model has one NaN, so only the unpacked values agree.
The last section restates three of these facts in other forms, each from the theorems here.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.NativeOperations

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A binary32 word. -/
private abbrev b32 (bits : Nat) : Model .binary32 := Model.ofNatBits bits

/-- The bits of a binary32 value. -/
private abbrev bits32 (value : Binary32) : Nat := (ExecFloat.Binary.toModel value).toNatBits

/-- The bits of a binary64 value. -/
private abbrev bits64 (value : Binary64) : Nat := (ExecFloat.Binary.toModel value).toNatBits

local notation "single " x => (ExecFloat.Binary.ofFloat32 x : Binary32)

local notation "double " x => (ExecFloat.Binary.ofFloat x : Binary64)

/-! ## NaN payloads: where words differ and unpacked values agree -/

-- `abs` of a negative quiet NaN with payload 1 keeps the payload; Lean's model packs its one NaN.
example : (Model.abs (b32 0xffc00001)).toNatBits = 0x7fc00001 := by decide +kernel
example : (Model.ofModel .binary32 (Model.toModel (b32 0xffc00001)).abs).toNatBits =
    0x7fc00000 := by
  rw [← Model.toModel_abs rfl]
  decide +kernel

-- So the word-level statement asks for canonical operands: this word is not canonical.
example : ¬Model.IsModelCanonical (b32 0xffc00001) := fun h =>
  absurd ((Model.isModelCanonical_iff rfl _).1 h (by decide +kernel)) (by decide +kernel)

-- The canonical NaN and every number are canonical.
example : Model.IsModelCanonical (b32 0x7fc00000) :=
  (Model.isModelCanonical_iff rfl _).2 fun _ => by decide +kernel
example : Model.IsModelCanonical (b32 0x80000000) :=
  Model.isModelCanonical_of_isNaN_eq_false rfl (by decide +kernel)

/-! ## Every IEEE descriptor, every word -/

section Model

variable {fmt : FloatFormat}

example (hfmt : fmt.isIEEE = true) (x : Model fmt) :
    Model.toModel (Model.abs x) = (Model.toModel x).abs :=
  Model.toModel_abs hfmt x

example (hfmt : fmt.isIEEE = true) (x y : Model fmt) :
    Model.toModel (Model.minimum x y) = (Model.toModel x).minimum (Model.toModel y) ∧
      Model.toModel (Model.maximum x y) = (Model.toModel x).maximum (Model.toModel y) ∧
      Model.toModel (Model.minimumNumber x y) =
        (Model.toModel x).minimumNumber (Model.toModel y) ∧
      Model.toModel (Model.maximumNumber x y) =
        (Model.toModel x).maximumNumber (Model.toModel y) :=
  ⟨Model.toModel_minimum hfmt x y, Model.toModel_maximum hfmt x y,
    Model.toModel_minimumNumber hfmt x y, Model.toModel_maximumNumber hfmt x y⟩

-- On canonical words the words agree, a NaN operand included.
example (hfmt : fmt.isIEEE = true) {x y : Model fmt} (hx : Model.IsModelCanonical x)
    (hy : Model.IsModelCanonical y) :
    Model.abs x = Model.ofModel fmt (Model.toModel x).abs ∧
      Model.minimumNumber x y =
        Model.ofModel fmt ((Model.toModel x).minimumNumber (Model.toModel y)) ∧
      Model.maximumNumber x y =
        Model.ofModel fmt ((Model.toModel x).maximumNumber (Model.toModel y)) :=
  ⟨Model.abs_eq_ofModel_abs hfmt hx, Model.minimumNumber_eq_ofModel_minimumNumber hfmt hx hy,
    Model.maximumNumber_eq_ofModel_maximumNumber hfmt hx hy⟩

-- Finite operands of an extremum give a finite result with the real `min` or `max`.
example (x y : Model fmt) (hx : Model.isFinite x = true) (hy : Model.isFinite y = true) :
    Model.isFinite (Model.minimum x y) = true ∧ Model.isFinite (Model.minimumNumber x y) = true ∧
      Model.isFinite (Model.maximumNumber x y) = true ∧
      Model.toReal (Model.minimumNumber x y) = min (Model.toReal x) (Model.toReal y) ∧
      Model.toReal (Model.maximumNumber x y) = max (Model.toReal x) (Model.toReal y) :=
  ⟨Model.isFinite_minimum x y hx hy, Model.isFinite_minimumNumber x y hx hy,
    Model.isFinite_maximumNumber x y hx hy, Model.toReal_minimumNumber_eq_min_of_isFinite x y hx hy,
    Model.toReal_maximumNumber_eq_max_of_isFinite x y hx hy⟩

end Model

/-! ## The native operations at explicit words -/

-- `minimum (-0) (+0)` is `-0` and `maximum (-0) (+0)` is `+0`, in either order.
example : bits32 (single (Float32.minimum (Float32.ofBits 0x00000000)
    (Float32.ofBits 0x80000000))) = 0x80000000 := by
  rw [ExecFloat.Binary.ofFloat32_minimum]
  decide +kernel
example : bits32 (single (Float32.maximum (Float32.ofBits 0x80000000)
    (Float32.ofBits 0x00000000))) = 0x00000000 := by
  rw [ExecFloat.Binary.ofFloat32_maximum]
  decide +kernel

-- A NaN operand: `minimum` is the canonical NaN, and the number extrema return the number `1`.
example : bits32 (single (Float32.minimum (Float32.ofBits 0x7fc00000)
    (Float32.ofBits 0x3f800000))) = 0x7fc00000 := by
  rw [ExecFloat.Binary.ofFloat32_minimum]
  decide +kernel
example : bits32 (single (Float32.minimumNumber (Float32.ofBits 0x7fc00000)
    (Float32.ofBits 0x3f800000))) = 0x3f800000 := by
  rw [ExecFloat.Binary.ofFloat32_minimumNumber]
  decide +kernel
example : bits32 (single (Float32.maximumNumber (Float32.ofBits 0x3f800000)
    (Float32.ofBits 0x7fc00000))) = 0x3f800000 := by
  rw [ExecFloat.Binary.ofFloat32_maximumNumber]
  decide +kernel

-- The maximum of `-inf` and the least subnormal is the subnormal.
example : bits32 (single (Float32.maximum (Float32.ofBits 0xff800000)
    (Float32.ofBits 0x00000001))) = 0x00000001 := by
  rw [ExecFloat.Binary.ofFloat32_maximum]
  decide +kernel

-- The absolute value of `-inf` is `+inf`, and that of a NaN is the canonical NaN.
example : bits32 (single (Float32.abs (Float32.ofBits 0xff800000))) = 0x7f800000 := by
  rw [ExecFloat.Binary.ofFloat32_abs]
  decide +kernel
example : bits32 (single (Float32.abs (Float32.ofBits 0x7fc00000))) = 0x7fc00000 := by
  rw [ExecFloat.Binary.ofFloat32_abs]
  decide +kernel

-- Binary64: the minimum of `+0` and `-0`, and the absolute value of `-2`.
example : bits64 (double (Float.minimum (Float.ofBits 0)
    (Float.ofBits 0x8000000000000000))) = 0x8000000000000000 := by
  rw [ExecFloat.Binary.ofFloat_minimum]
  decide +kernel
example : bits64 (double (Float.abs (Float.ofBits 0xc000000000000000))) =
    0x4000000000000000 := by
  rw [ExecFloat.Binary.ofFloat_abs]
  decide +kernel

/-! ## The fused multiply-add -/

-- `3 * 5 + (-15)` is an exact zero sum of opposite signs: `+0`.
example : bits32 (single (Float32.fma (Float32.ofBits 0x40400000) (Float32.ofBits 0x40a00000)
    (Float32.ofBits 0xc1700000))) = 0x00000000 := by
  rw [ExecFloat.Binary.ofFloat32_fma_of_isFinite _ _ _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)]
  decide +kernel

-- `2 ^ 127 * 2 + 0` overflows to `+inf`: the operands are finite, the result is not.
example : bits32 (single (Float32.fma (Float32.ofBits 0x7f000000) (Float32.ofBits 0x40000000)
    (Float32.ofBits 0x00000000))) = 0x7f800000 := by
  rw [ExecFloat.Binary.ofFloat32_fma_of_isFinite _ _ _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)]
  decide +kernel

-- `(1 + 2 ^ -23) * (1 - 2 ^ -23) + (-1)` is `-2 ^ -46` exactly: the product alone rounds to `1`,
-- so the unfused sum is `0`, and the fused one keeps the difference.
example : bits32 (single (Float32.fma (Float32.ofBits 0x3f800001) (Float32.ofBits 0x3f7ffffe)
    (Float32.ofBits 0xbf800000))) = 0xa8800000 := by
  rw [ExecFloat.Binary.ofFloat32_fma_of_isFinite _ _ _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)]
  decide +kernel

example (x y z : Float) (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hz : z.isFinite = true) :
    (double (Float.fma x y z)) = ExecFloat.Binary.fma (double x) (double y) (double z) :=
  ExecFloat.Binary.ofFloat_fma_of_isFinite x y z hx hy hz

/-! ## Other forms of the same facts -/

section Caller

variable {fmt : FloatFormat}

-- Lean's unpacked `maximum` of two finite words is the unpacked value of one of them, the one
-- of the larger real value.
example (hfmt : fmt.isIEEE = true) {x y : Model fmt} (hx : Model.isFinite x = true)
    (hy : Model.isFinite y = true) :
    (Model.toModel x).maximum (Model.toModel y) = Model.toModel x ∧
        Model.toReal y ≤ Model.toReal x ∨
      (Model.toModel x).maximum (Model.toModel y) = Model.toModel y ∧
        Model.toReal x ≤ Model.toReal y := by
  have hreal := Model.toReal_maximum_eq_max_of_isFinite x y hx hy
  rw [← Model.toModel_maximum hfmt]
  rw [Model.maximum_eq_ite_totalOrder x y (Model.isNaN_eq_false_of_isFinite_eq_true x hx)
    (Model.isNaN_eq_false_of_isFinite_eq_true y hy)] at hreal ⊢
  by_cases horder : Model.totalOrder x y = true
  · rw [ite_eq_left horder] at hreal ⊢
    exact Or.inr ⟨rfl, hreal ▸ le_max_left _ _⟩
  · rw [ite_eq_right horder] at hreal ⊢
    exact Or.inl ⟨rfl, hreal ▸ le_max_right _ _⟩

-- The import of a native `maximum` is Lean's unpacked maximum of the imports, packed.
example (x y : Float32) :
    ExecFloat.Binary.toModel (single (Float32.maximum x y)) =
      Model.ofModel _ ((Model.toModel (ExecFloat.Binary.toModel (single x))).maximum
        (Model.toModel (ExecFloat.Binary.toModel (single y)))) := by
  rw [ExecFloat.Binary.ofFloat32_maximum, ExecFloat.Binary.toModel_maximum]
  exact Model.maximum_eq_ofModel_maximum rfl (ExecFloat.Binary.isModelCanonical_ofFloat32 x)
    (ExecFloat.Binary.isModelCanonical_ofFloat32 y)

-- The fused multiply-add of the specification on operands whose unpacked values are finite.
example (hfmt : fmt.isIEEE = true) (x y z : Model fmt) (hx : (Model.toModel x).isFinite = true)
    (hy : (Model.toModel y).isFinite = true) (hz : (Model.toModel z).isFinite = true) :
    Model.Spec.fma x y z =
      Model.ofModel fmt
        (Float.Model.UnpackedFloat.fma (FloatFormat.toModel fmt) (Model.toModel x)
          (Model.toModel y) (Model.toModel z)) :=
  (Model.Proof.fma_eq_spec x y z).symm.trans
    (Model.fma_eq_ofModel_fma_of_isFinite hfmt x y z hx hy hz)

end Caller

end FloatLibTests.Conformance.BinaryInterchange.NativeOperations
