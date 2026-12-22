/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.Block.Configured
public import FloatLib.Floats.Formats.OCP.MX.Standard.Format

/-!
# OCP MX conversion outcomes

These conversions use the general coded-tensor quantizer for any grouping and scale-selection
policy. Their flags are decided position by position, overflow after rounding as in §5.3: a
position under the NaN scale overflowed, and at a finite scale its input divided by the scale
overflows when nearest-even rounding with an unbounded exponent range takes it outside the
element's finite range (`Element.roundsOut`). The input is one numerical value for the whole
tensor, so a source infinity or exceptional value maps to a tensor of NaN scales and zero element
words, with `mappedSpecial` set. The finite quantization contract is the same reconstruction and
stored-code contract as for other coded tensors.

`Conversion.quantizer` is an explicit alternative quantizer with these special-value and reporting
policies. Its context is the scale-selection policy; `policy group profile` supplies the standard
max-binade selection. No additional global quantizer instance is installed.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.OCP.MX.Standard

open FloatLib.Numerics

variable {ι γ : Type}

/-- NaN scales with zero element words, for every group and position of an OCP tensor. -/
def nanTensor (group : ι → γ) (profile : Profile) (overflow : OverflowMode) :
    Block.Tensor (format group profile overflow) where
  scales := (fun _ => E8M0.ofNatBits 255, ())
  elements _ := 0

namespace Conversion

variable [Fintype ι] {group : ι → γ} {profile : Profile} {overflow : OverflowMode}

/--
OCP flags of a stored tensor, position by position. The flags of the general block conversion
(`ExecFloat.Block.Conversion.status`) give `inexact`, against the rational value of each input,
`underflow`, for a nonzero input stored as a finite zero, and `overflow` for a position that is not
finite: the NaN scale of an exponent above `127`, or an FP8 element that overflowed under OVF.
At a finite scale, with `v` the input divided by the scale, `overflow` is also raised when `v`
overflows after nearest-even rounding (`Element.roundsOut`), and `saturated` when such a `v` is
stored as the finite endpoint of its sign, as SAT and the elements without NaN or infinity do. So
in E4M3, `v = 450` is inexact and `v = 465` overflows, and a NaN scale in one block leaves the
flags of the other blocks.
-/
def status (input : ι → SignedRat)
    (rounded : ExecFloat.Block (format group profile overflow)) : ExecFloat.ConversionStatus :=
  let tensor := rounded.toCode
  let scaled i := input i * SignedRat.ofRat (1 / tensor.scale i)
  let outside i :=
    (tensor.scales.1 (group i)).exponent?.isSome && Element.roundsOut profile (scaled i).value
  let flags := ExecFloat.Block.Conversion.status input rounded
  { flags with
    overflow := flags.overflow || decide (∃ i, outside i = true)
    saturated := decide (∃ i, outside i = true ∧
      tensor.elements i = Element.endpoint profile (scaled i).negative) }

/-- Quantize finite inputs and map non-finite sources to NaN scales, retaining OCP status flags. -/
def run (group : ι → γ) (profile : Profile) (overflow : OverflowMode)
    (selection : Block.Policy ι γ) :
    NumericalValue (ι → SignedRat) →
      ExecFloat.ConversionOutcome (ExecFloat.Block (format group profile overflow)) :=
  ExecFloat.Conversion.runFinite
    (ExecFloat.Block.quantize (format group profile overflow) selection) status
    (.map (ExecFloat.Block.ofCode (nanTensor group profile overflow)))

/-- Finite OCP conversion satisfies the coded-tensor rounding relation with OCP flags;
non-finite sources produce the designated NaN tensor and `mappedSpecial`. -/
def Spec (group : ι → γ) (profile : Profile) (overflow : OverflowMode)
    (selection : Block.Policy ι γ) :
    NumericalValue (ι → SignedRat) →
      ExecFloat.ConversionOutcome (ExecFloat.Block (format group profile overflow)) → Prop :=
  ExecFloat.Conversion.FiniteSpec
    (ExecFloat.Block.Quantizes (format group profile overflow) selection) status
    (.map (ExecFloat.Block.ofCode (nanTensor group profile overflow)))

/-- OCP reporting and special-value mapping preserve the complete finite quantization contract. -/
theorem implements_run (group : ι → γ) (profile : Profile) (overflow : OverflowMode) :
    Quantization.Spec.Implements (Spec group profile overflow) (run group profile overflow) := by
  intro selection input
  exact ExecFloat.Conversion.implements_runFinite
    (ExecFloat.Block.quantize (format group profile overflow) selection)
    (ExecFloat.Block.Quantizes (format group profile overflow) selection)
    (ExecFloat.Block.quantizes_quantize (format group profile overflow) selection) status
    (.map (ExecFloat.Block.ofCode (nanTensor group profile overflow))) input

/-- An explicit quantizer with OCP status reporting and special-value mapping, under a supplied
scale-selection policy. -/
@[instance_reducible] def quantizer (group : ι → γ) (profile : Profile)
    (overflow : OverflowMode) :
    ExecFloat.Quantizer (ExecFloat.Block (format group profile overflow)) (ι → SignedRat) where
  Context := Block.Policy ι γ
  run := run group profile overflow
  spec := Spec group profile overflow
  correct := implements_run group profile overflow

end Conversion

end FloatLib.Floats.Formats.OCP.MX.Standard
