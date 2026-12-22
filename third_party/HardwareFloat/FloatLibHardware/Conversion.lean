/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Configured.Storage.Codecs
public import FloatLib.Floats.Formats.BinaryInterchange.Configured.Type
public import FloatLib.Floats.Formats.BinaryInterchange.Configured.Value.Core
public import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog
public import IEEEFloat.Spec.Bijection

/-!
# Words of FloatLib as words of lean-hardware-float

Both libraries describe a binary format by its field widths and store a value as its interchange
word, so a conversion copies the bits. `hardwareFormat` maps a FloatLib descriptor to the format
of lean-hardware-float with the same fields (its precision counts the hidden bit), and `toHardware`
and `ofHardware` convert the words of any format. The configured carriers such as `Binary32` go
through their model word (`configuredToHardware`, `configuredOfHardware`).

At a concrete format the words of lean-hardware-float are bit vectors of its width, `BitVec 32` at
binary32, which are the types of its operations such as `X86Float.F32.add`. The conversions of the
standard types have names, e.g. `binary32ToBits` and `binary32OfBits`.
-/

@[expose] public section

namespace FloatLib.HardwareFloat

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The lean-hardware-float format with the fields of `fmt`. Its precision counts the hidden bit. -/
def hardwareFormat (fmt : FloatFormat) : IEEEFloat.Format := ⟨fmt.expWidth, fmt.fracWidth + 1⟩

/-- The two libraries' binary16 formats correspond. -/
theorem hardwareFormat_binary16 :
    hardwareFormat FloatFormat.binary16 = IEEEFloat.Format.binary16 := rfl

/-- The two libraries' bfloat16 formats correspond. -/
theorem hardwareFormat_bfloat16 :
    hardwareFormat FloatFormat.bfloat16 = IEEEFloat.Format.bfloat16 := rfl

/-- The two libraries' binary32 formats correspond. -/
theorem hardwareFormat_binary32 :
    hardwareFormat FloatFormat.binary32 = IEEEFloat.Format.binary32 := rfl

/-- The two libraries' binary64 formats correspond. -/
theorem hardwareFormat_binary64 :
    hardwareFormat FloatFormat.binary64 = IEEEFloat.Format.binary64 := rfl

/-- The two libraries' binary128 formats correspond. -/
theorem hardwareFormat_binary128 :
    hardwareFormat FloatFormat.binary128 = IEEEFloat.Format.binary128 := rfl

variable {fmt : FloatFormat}

/-- The word of a FloatLib value, as a word of lean-hardware-float. -/
def toHardware (x : Model fmt) : IEEEFloat.Bits (hardwareFormat fmt) := x.bits

/-- The FloatLib value with a given word of lean-hardware-float. -/
def ofHardware (b : IEEEFloat.Bits (hardwareFormat fmt)) : Model fmt := ⟨b⟩

/-- Converting to lean-hardware-float and back returns the value. -/
@[simp] theorem ofHardware_toHardware (x : Model fmt) : ofHardware (toHardware x) = x := rfl

/-- Converting from lean-hardware-float and back returns the word. -/
@[simp] theorem toHardware_ofHardware (b : IEEEFloat.Bits (hardwareFormat fmt)) :
    toHardware (ofHardware b) = b := rfl

/-- Conversion keeps the word, so distinct values have distinct images. -/
theorem toHardware_injective : Function.Injective (toHardware (fmt := fmt)) :=
  Function.LeftInverse.injective ofHardware_toHardware

/-- Both words are the same natural number. -/
theorem toNat_toHardware (x : Model fmt) : (toHardware x).toNat = x.toNatBits := rfl

section Configured

variable {plan : Configured.StoragePlan fmt} {code : Type}
    [ExecFloat.ModelCodec plan (Model fmt) code]

local notation "Value" =>
  ExecFloat.Binary fmt.expWidth fmt.fracWidth fmt.encoding fmt.exponentBias
    fmt.expWidth_ge_two fmt.fracWidth_pos fmt.exponentBias_pos
    fmt.exponentBias_le_maxFinite plan code

/-- The word of a configured value, as a word of lean-hardware-float. -/
def configuredToHardware (x : Value) : IEEEFloat.Bits (hardwareFormat fmt) :=
  toHardware (ExecFloat.Binary.toModel x)

/-- The configured value with a given word of lean-hardware-float. -/
def configuredOfHardware (b : IEEEFloat.Bits (hardwareFormat fmt)) : Value :=
  ExecFloat.Binary.ofModel (ofHardware b)

/-- Converting a configured value to lean-hardware-float and back returns the value. -/
@[simp] theorem configuredOfHardware_configuredToHardware (x : Value) :
    configuredOfHardware (configuredToHardware x) = x :=
  Configured.Family.ofModel_toModel x

/-- Converting a word to a configured value and back returns the word. -/
@[simp] theorem configuredToHardware_configuredOfHardware
    (b : IEEEFloat.Bits (hardwareFormat fmt)) :
    configuredToHardware (configuredOfHardware b : Value) = b :=
  congrArg toHardware (Configured.Family.toModel_ofModel (ofHardware b))

end Configured

/-! ## The interchange formats -/

/--
`word_conversions binary32 : Binary32 ↔ 32` defines the conversions `binary32ToBits` and
`binary32OfBits` between a configured type and the bit vectors that the operations of
lean-hardware-float take, with their two round trips.
-/
local macro "word_conversions " name:ident " : " carrier:ident " ↔ " width:num : command => do
  let toBits := Lean.mkIdent (name.getId.appendAfter "ToBits")
  let ofBits := Lean.mkIdent (name.getId.appendAfter "OfBits")
  let ofTo := Lean.mkIdent (ofBits.getId.appendAfter ("_" ++ toBits.getId.toString))
  let toOf := Lean.mkIdent (toBits.getId.appendAfter ("_" ++ ofBits.getId.toString))
  `(/-- The word of a value of this format. -/
    def $toBits (x : $carrier) : BitVec $width := configuredToHardware x
    /-- The value with a given word of this format. -/
    def $ofBits (b : BitVec $width) : $carrier := configuredOfHardware b
    /-- A value of this format is recovered from its word. -/
    @[simp] theorem $ofTo (x : $carrier) : $ofBits ($toBits x) = x :=
      configuredOfHardware_configuredToHardware x
    /-- A word is recovered from its value in this format. -/
    @[simp] theorem $toOf (b : BitVec $width) : $toBits ($ofBits b) = b := by
      unfold $toBits $ofBits
      exact configuredToHardware_configuredOfHardware _)

word_conversions binary16 : Binary16 ↔ 16
word_conversions bfloat16 : BFloat16 ↔ 16
word_conversions binary32 : Binary32 ↔ 32
word_conversions binary64 : Binary64 ↔ 64
word_conversions binary128 : Binary128 ↔ 128

end FloatLib.HardwareFloat
