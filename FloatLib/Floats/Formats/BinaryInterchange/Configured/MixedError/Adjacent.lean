/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Adjacent
public import FloatLib.Floats.Formats.BinaryInterchange.Configured.MixedError -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.BinaryInterchange.Configured.Operations.Proof

/-!
# Configured `nextUp` and `nextDown` in an error analysis

`nextUp` and `nextDown` of a configured value move it to the neighbouring value of the format.
For an IEEE descriptor and a finite value with a finite neighbour, that is the successor or the
predecessor of its real value on the grid (`toReal_nextUp`, `toReal_nextDown`), so the step is
at most one ulp (`abs_toReal_nextUp_sub_le`, `abs_toReal_nextDown_sub_le`): relative error `2 u`
and absolute error `2 η` against the value itself (`nextUp_rounding`, `nextDown_rounding`).

The neighbour is finite when the value is strictly inside the finite range on the side of the
step (`isFinite_nextUp_of_lt`, `isFinite_nextDown_of_lt`), in every encoding.

Each theorem decodes its operand and applies the descriptor-model theorem of
`Analysis.Adjacent`.
-/

@[expose] public section

namespace FloatLib.Floats.ExecFloat.Binary

open FloatLib.Numerics
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange

variable {format : FloatFormat} {plan : Configured.StoragePlan format} {code : Type}
    [FloatLib.Floats.ExecFloat.ModelCodec plan (Model format) code]

local notation "Value" =>
  ExecFloat.Binary format.expWidth format.fracWidth format.encoding format.exponentBias
    format.expWidth_ge_two format.fracWidth_pos format.exponentBias_pos
    format.exponentBias_le_maxFinite plan code

/-- `nextUp` of a finite configured value below the largest finite value is finite. -/
theorem isFinite_nextUp_of_lt {value : Value} (hvalue : isFinite value = true)
    (hlt : toReal value < Model.toReal (Model.posMaxFinite format)) :
    isFinite (nextUp value) = true := by
  unfold isFinite toReal at *
  rw [toModel_nextUp]
  exact Model.isFinite_nextUp_of_lt hvalue hlt

/-- `nextDown` of a finite configured value above the most negative finite value is finite. -/
theorem isFinite_nextDown_of_lt {value : Value} (hvalue : isFinite value = true)
    (hlt : -Model.toReal (Model.posMaxFinite format) < toReal value) :
    isFinite (nextDown value) = true := by
  unfold isFinite toReal at *
  rw [toModel_nextDown]
  exact Model.isFinite_nextDown_of_lt hvalue hlt

/--
For an IEEE descriptor, a finite `nextUp` of a finite configured value is the successor of its
real value on the grid of the format.
-/
theorem toReal_nextUp {value : Value} (hvalue : isFinite value = true)
    (hresult : isFinite (nextUp value) = true) (hformat : format.isIEEE = true := by ieee_format) :
    toReal (nextUp value) =
      Flocq.succ (β := binaryRadix) (fexp := Model.fexpOf format) (toReal value) := by
  unfold isFinite toReal at *
  rw [toModel_nextUp] at hresult ⊢
  exact Model.toReal_nextUp hformat hvalue hresult

/--
For an IEEE descriptor, a finite `nextDown` of a finite configured value is the predecessor of
its real value on the grid of the format.
-/
theorem toReal_nextDown {value : Value} (hvalue : isFinite value = true)
    (hresult : isFinite (nextDown value) = true)
    (hformat : format.isIEEE = true := by ieee_format) :
    toReal (nextDown value) =
      Flocq.pred (β := binaryRadix) (fexp := Model.fexpOf format) (toReal value) := by
  unfold isFinite toReal at *
  rw [toModel_nextDown] at hresult ⊢
  exact Model.toReal_nextDown hformat hvalue hresult

/-- A finite configured `nextUp` of a finite value is within one ulp of that value. -/
theorem abs_toReal_nextUp_sub_le {value : Value} (hvalue : isFinite value = true)
    (hresult : isFinite (nextUp value) = true) (hformat : format.isIEEE = true := by ieee_format) :
    |toReal (nextUp value) - toReal value| ≤ Model.ulpAt format (toReal value) := by
  unfold isFinite toReal at *
  rw [toModel_nextUp] at hresult ⊢
  exact Model.abs_toReal_nextUp_sub_le hformat hvalue hresult

/-- A finite configured `nextDown` of a finite value is within one ulp of that value. -/
theorem abs_toReal_nextDown_sub_le {value : Value} (hvalue : isFinite value = true)
    (hresult : isFinite (nextDown value) = true)
    (hformat : format.isIEEE = true := by ieee_format) :
    |toReal (nextDown value) - toReal value| ≤ Model.ulpAt format (toReal value) := by
  unfold isFinite toReal at *
  rw [toModel_nextDown] at hresult ⊢
  exact Model.abs_toReal_nextDown_sub_le hformat hvalue hresult

/--
For an IEEE descriptor, a finite configured `nextUp` of a finite value has relative error `2 u`
and absolute error `2 η` against the value itself.
-/
theorem nextUp_rounding {value : Value} (hvalue : isFinite value = true)
    (hresult : isFinite (nextUp value) = true) (hformat : format.isIEEE = true := by ieee_format) :
    MixedError (toReal (nextUp value)) (toReal value) (2 * Model.unitRoundoffAt format)
      (2 * Model.underflowErrorAt format) := by
  unfold isFinite toReal at *
  rw [toModel_nextUp] at hresult ⊢
  exact Model.nextUp_rounding hformat hvalue hresult

/--
For an IEEE descriptor, a finite configured `nextDown` of a finite value has relative error
`2 u` and absolute error `2 η` against the value itself.
-/
theorem nextDown_rounding {value : Value} (hvalue : isFinite value = true)
    (hresult : isFinite (nextDown value) = true)
    (hformat : format.isIEEE = true := by ieee_format) :
    MixedError (toReal (nextDown value)) (toReal value) (2 * Model.unitRoundoffAt format)
      (2 * Model.underflowErrorAt format) := by
  unfold isFinite toReal at *
  rw [toModel_nextDown] at hresult ⊢
  exact Model.nextDown_rounding hformat hvalue hresult

end FloatLib.Floats.ExecFloat.Binary
