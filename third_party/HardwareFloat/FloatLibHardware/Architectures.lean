/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLibHardware.Division
public import FloatLibHardware.SquareRoot
public import X86Float.API
public import X86Float.APIHalf
public import AArch64Float.API

/-!
# The operations of each architecture

`operationsAgree` is one statement over every IEEE format with at least two fraction bits and every
conforming policy. The rest of the file names its instances:

* `x86_agrees` and `aarch64_agrees` for the SSE and A64 rules in any format;
* the tables of the functions that lean-hardware-float gives for a format, such as
  `x86F32` for `X86Float.F32`, with the theorem for each. They are the generic tables by
  definition.

SSE has no scalar arithmetic in binary16 or bfloat16: the x86 tables there are the SSE rules at
those formats, not a model of the AVX512 instructions. A64 has none in binary128 or bfloat16, and
the pinned tag of lean-hardware-float names no operations for them. There `aarch64Operations` is
its generic A64 specification at that format.
-/

@[expose] public section

namespace FloatLib.HardwareFloat

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model (IEEERoundingMode)

variable {fmt : FloatFormat}

/-- **The operations agree** in every IEEE format with at least two fraction bits, under every
conforming policy and in every mode both libraries have. -/
theorem operationsAgree {P : IEEEFloat.Policy} (hP : Conforms P (hardwareFormat fmt))
    (h : fmt.isIEEE = true) (hfrac : 2 ≤ fmt.fracWidth) {mode : IEEERoundingMode}
    {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? mode = some rm) :
    OperationsAgree P.tininess P.fmaZeroInfQNaN mode (.ofPolicy P fmt rm) where
  add := add_agrees hP h hfrac hm
  sub := sub_agrees hP h hfrac hm
  mul := mul_agrees hP h hfrac hm
  div := div_agrees hP h hfrac hm
  sqrt := sqrt_agrees hP h hfrac hm
  fma := fma_agrees hP h hfrac hm

/-- The SSE rules agree with FloatLib in every IEEE format with at least two fraction bits. -/
theorem x86_agrees (h : fmt.isIEEE = true) (hfrac : 2 ≤ fmt.fracWidth) {mode : IEEERoundingMode}
    {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? mode = some rm) :
    OperationsAgree .afterRounding false mode (.ofPolicy X86Float.x86Policy fmt rm) :=
  operationsAgree (conforms_x86Policy (wf_hardwareFormat hfrac)) h hfrac hm

/-- The A64 operations in the format `fmt` and the environment `env`. -/
def aarch64Operations (fmt : FloatFormat) (env : AArch64Float.Env) : Operations fmt where
  add := AArch64Float.Spec.fadd (hardwareFormat fmt) env
  sub := AArch64Float.Spec.fsub (hardwareFormat fmt) env
  mul := AArch64Float.Spec.fmul (hardwareFormat fmt) env
  div := AArch64Float.Spec.fdiv (hardwareFormat fmt) env
  sqrt := AArch64Float.Spec.fsqrt (hardwareFormat fmt) env
  fma := AArch64Float.Spec.fmadd (hardwareFormat fmt) env

/-- The A64 rules agree with FloatLib in every IEEE format with at least two fraction bits, when
the environment keeps subnormal numbers and does not trap underflow, as the default one does. -/
theorem aarch64_agrees (h : fmt.isIEEE = true) (hfrac : 2 ≤ fmt.fracWidth)
    {env : AArch64Float.Env} (hfz : env.fz = false) (hfz16 : env.fz16 = false)
    (hufe : env.ufe = false) :
    OperationsAgree .beforeRounding true (modeOfRMode env.rmode) (aarch64Operations fmt env) :=
  operationsAgree (conforms_aarch64Policy hfz hfz16 hufe (wf_hardwareFormat hfrac)) h hfrac
    (hardwareMode?_modeOfRMode env.rmode)

/-! The tables are inlined before compilation, so a module that imports the compiled versions of
lean-hardware-float (`X86Float.Fast.Csimp` or `AArch64Float.Csimp`) runs those. -/

/-- `x86_format x86F32 : X86Float.F32 = binary32` defines the table `x86F32` of the operations in
the namespace `X86Float.F32` and proves that they agree with FloatLib. -/
local macro "x86_format " name:ident " : " ops:ident " = " fmt:ident : command => do
  let op (s : String) := Lean.mkIdent (ops.getId ++ Lean.Name.mkSimple s)
  let agrees := Lean.mkIdent (name.getId.appendAfter "_agrees")
  `(/-- The x86 operations of lean-hardware-float in this format. -/
    @[macro_inline] def $name (rm : IEEEFloat.RoundingMode) : Operations .$fmt:ident where
      add := $(op "addWith") rm
      sub := $(op "subWith") rm
      mul := $(op "mulWith") rm
      div := $(op "divWith") rm
      sqrt := $(op "sqrtWith") rm
      fma := $(op "fmaWith") rm
    /-- The x86 operations in this format agree with FloatLib. -/
    theorem $agrees {mode : IEEERoundingMode} {rm : IEEEFloat.RoundingMode}
        (hm : hardwareMode? mode = some rm) :
        OperationsAgree .afterRounding false mode ($name rm) :=
      x86_agrees (fmt := .$fmt:ident) rfl (by decide) hm)

/-- `aarch64_format aarch64F32 : AArch64Float.F32 = binary32` defines the table `aarch64F32` of the
operations in the namespace `AArch64Float.F32` and proves that they agree with FloatLib. -/
local macro "aarch64_format " name:ident " : " ops:ident " = " fmt:ident : command => do
  let op (s : String) := Lean.mkIdent (ops.getId ++ Lean.Name.mkSimple s)
  let agrees := Lean.mkIdent (name.getId.appendAfter "_agrees")
  `(/-- The AArch64 operations of lean-hardware-float in this format. -/
    @[macro_inline] def $name (env : AArch64Float.Env) : Operations .$fmt:ident where
      add := $(op "addWith") env
      sub := $(op "subWith") env
      mul := $(op "mulWith") env
      div := $(op "divWith") env
      sqrt := $(op "sqrtWith") env
      fma := $(op "maddWith") env
    /-- The AArch64 operations in this format agree with FloatLib, when the environment keeps
    subnormal numbers and does not trap underflow. -/
    theorem $agrees {env : AArch64Float.Env} (hfz : env.fz = false) (hfz16 : env.fz16 = false)
        (hufe : env.ufe = false) :
        OperationsAgree .beforeRounding true (modeOfRMode env.rmode) ($name env) :=
      aarch64_agrees (fmt := .$fmt:ident) rfl (by decide) hfz hfz16 hufe)

x86_format x86F16 : X86Float.F16 = binary16
x86_format x86BF16 : X86Float.BF16 = bfloat16
x86_format x86F32 : X86Float.F32 = binary32
x86_format x86F64 : X86Float.F64 = binary64
aarch64_format aarch64F16 : AArch64Float.F16 = binary16
aarch64_format aarch64F32 : AArch64Float.F32 = binary32
aarch64_format aarch64F64 : AArch64Float.F64 = binary64

/-- The A64 rules at binary128 agree with FloatLib. -/
theorem aarch64_binary128_agrees {env : AArch64Float.Env} (hfz : env.fz = false)
    (hfz16 : env.fz16 = false) (hufe : env.ufe = false) :
    OperationsAgree .beforeRounding true (modeOfRMode env.rmode)
      (aarch64Operations .binary128 env) :=
  aarch64_agrees rfl (by decide) hfz hfz16 hufe

/-- The A64 rules at bfloat16 agree with FloatLib. -/
theorem aarch64_bfloat16_agrees {env : AArch64Float.Env} (hfz : env.fz = false)
    (hfz16 : env.fz16 = false) (hufe : env.ufe = false) :
    OperationsAgree .beforeRounding true (modeOfRMode env.rmode)
      (aarch64Operations .bfloat16 env) :=
  aarch64_agrees rfl (by decide) hfz hfz16 hufe

end FloatLib.HardwareFloat
