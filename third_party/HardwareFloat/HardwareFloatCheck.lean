/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

import AArch64Float
import FloatLib.Floats.Formats.BinaryInterchange.Configured
import FloatLibHardware
import X86Float

/-!
# Compiled comparison of the arithmetic operations

`lake -d third_party/HardwareFloat exe hardwareFloatCheck [COUNT] [SEED]` runs `add`, `sub`, `mul`,
`div`, `sqrt` and `fma` of FloatLib and of lean-hardware-float on the same operands and tests
`CallAgrees` on every pair of results, the relation of the theorems. The formats and rules are:

* binary16 and bfloat16 on x86 and AArch64, binary32 and binary64 on x86 and AArch64;
* binary128 under the AArch64 rules;
* the 80-bit x87 format under the x87 rules, through its canonical encodings.

The x86 and x87 operations run in the five IEEE modes and the AArch64 ones in the four of
`FPCR.RMode`. Where lean-hardware-float has compiled operations the check runs them, and otherwise
it runs its integer implementation (`Operations.reference`, which is proved equal to the
specification). The operands are all pairs and triples of the boundary words and `COUNT` random
rounds per format, each with several random operand pairs and triples.

FloatLib's words come from the format-generic `Model` operations with their status, and the
operations of the configured types such as `Binary32` must return the same words.
-/

namespace FloatLib.HardwareFloat.Check

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model (IEEERoundingMode IEEEOutcome)

variable {fmt : FloatFormat}

/-- The operation and its operand words, for a report. -/
def describe : Call (Model fmt) → String
  | .add x y => s!"add {x.toNatBits} {y.toNatBits}"
  | .sub x y => s!"sub {x.toNatBits} {y.toNatBits}"
  | .mul x y => s!"mul {x.toNatBits} {y.toNatBits}"
  | .div x y => s!"div {x.toNatBits} {y.toNatBits}"
  | .sqrt x => s!"sqrt {x.toNatBits}"
  | .fma x y z => s!"fma {x.toNatBits} {y.toNatBits} {z.toNatBits}"

/-- One architecture in one mode, on the words of `fmt`. -/
structure Hardware (fmt : FloatFormat) where
  /-- The architecture and the mode. -/
  name : String
  /-- The FloatLib mode it is compared with. -/
  mode : IEEERoundingMode
  /-- Its tininess rule. -/
  tininess : IEEEFloat.Tininess
  /-- Whether `0 × ∞ + NaN` with a quiet NaN raises invalid. -/
  zeroInfInvalid : Bool
  /-- The result of a call. -/
  run : Call (Model fmt) → IEEEFloat.Bits (hardwareFormat fmt) × IEEEFloat.Flags

/-- A table of x86 operations in the IEEE rounding modes. -/
def x86 (operations : IEEEFloat.RoundingMode → Operations fmt) : List (Hardware fmt) :=
  IEEERoundingMode.all.filterMap fun mode => (hardwareMode? mode).map fun rm =>
    { name := s!"x86 {mode}", mode, tininess := .afterRounding, zeroInfInvalid := false
      run := fun call => (operations rm).run (call.map toHardware) }

/-- A table of AArch64 operations in the four settings of `FPCR.RMode`. -/
def aarch64 (operations : AArch64Float.Env → Operations fmt) : List (Hardware fmt) :=
  [.rn, .rp, .rm, .rz].map fun rmode =>
    { name := s!"AArch64 {modeOfRMode rmode}", mode := modeOfRMode rmode
      tininess := .beforeRounding, zeroInfInvalid := true
      run := fun call => (operations { rmode }).run (call.map toHardware) }

/-- The x87 rules in the IEEE rounding modes, with operands and results in the encodings with an
explicit integer bit. -/
def x87 : List (Hardware fmt) :=
  IEEERoundingMode.all.filterMap fun mode => (hardwareMode? mode).map fun rm =>
    { name := s!"x87 {mode}", mode, tininess := .afterRounding, zeroInfInvalid := false
      run := fun call =>
        let r := (Operations.reference X86Float.x87Policy fmt rm).runExplicit
          (X86Float.x87Policy.nan.defaultNaN _) (call.map toExplicit)
        (r.1.dropJ, r.2) }

/-- The integer implementation under the SSE rules, for the formats without compiled operations. -/
def x86Reference (rm : IEEEFloat.RoundingMode) : Operations fmt :=
  .reference X86Float.x86Policy fmt rm

/-- The integer implementation under the A64 rules, for the formats without compiled operations. -/
def aarch64Reference (env : AArch64Float.Env) : Operations fmt :=
  .reference (AArch64Float.aarch64Policy env) fmt env.mode

/-- `configured% T` runs a call with the operations of the configured type `T`, given a mode, and
returns the word. -/
local macro "configured% " carrier:term:max : term =>
  `(fun (mode : IEEERoundingMode) call =>
    let read (x : Model _) : $carrier := configuredOfHardware (toHardware x)
    let word (x : $carrier) := configuredToHardware x
    match call with
    | .add x y => word ((read x).add (read y) (mode := mode))
    | .sub x y => word ((read x).sub (read y) (mode := mode))
    | .mul x y => word ((read x).mul (read y) (mode := mode))
    | .div x y => word ((read x).div (read y) (mode := mode))
    | .sqrt x => word ((read x).sqrt (mode := mode))
    | .fma x y z => word ((read x).fma (read y) (read z) (mode := mode)))

/-- Whether one call agrees. -/
def agrees (hw : Hardware fmt) (call : Call (Model fmt)) : Bool :=
  decide (CallAgrees hw.tininess hw.zeroInfInvalid hw.mode (hw.run call) call)

/-- The magnitudes where rounding, overflow, underflow and the special cases change, as words. -/
def boundaryWords (fmt : FloatFormat) : List (Model fmt) :=
  let one := fmt.exponentBias
  let half := 2 ^ (fmt.fracWidth - 1)
  let ones := 2 ^ fmt.fracWidth - 1
  let top := fmt.expAllOnesNat
  let fields : List (Nat × Nat) :=
    [(0, 0), (0, 1), (0, 2), (0, half), (0, ones), (1, 0), (1, 1), (1, ones), (2, 0),
      (one / 2, 0), (one / 2, ones), (one - fmt.fracWidth - 1, 0), (one - fmt.fracWidth, 1),
      (one - 1, 0), (one - 1, ones), (one, 0), (one, 1), (one, half), (one, ones), (one + 1, 0),
      (one + 1, half), (one + fmt.fracWidth, 1), (one + one / 2, 0), (one + one / 2, ones),
      (top - 1, 0), (top - 1, ones - 1), (top - 1, ones), (top, 0), (top, 1), (top, half),
      (top, half + 5)]
  fields.flatMap fun (e, m) => [Model.ofFields fmt false e m, Model.ofFields fmt true e m]

/-- One step of the splitmix64 generator: the output and the next state. -/
def splitmix (state : UInt64) : UInt64 × UInt64 :=
  let state := state + 0x9E3779B97F4A7C15
  let z := (state ^^^ (state >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), state)

/-- A random word. Half of the words are uniform and the others have an exponent near `near`. -/
def randomWord (fmt : FloatFormat) (near : Nat) : StateM UInt64 (Model fmt) := do
  let low ← modifyGet splitmix
  let high ← modifyGet splitmix
  let choice ← modifyGet splitmix
  let bits := high.toNat * 2 ^ 64 + low.toNat
  if choice &&& 1 == 0 then return Model.ofNatBits bits
  let spread := 2 * fmt.fracWidth + 8
  let exponent := near + (choice >>> 1).toNat % spread - spread / 2
  return Model.ofFields fmt (choice >>> 63 == 1) (min exponent (fmt.expAllOnesNat - 1)) bits

/-- Random operands of the six operations. The later operands are often close to the exponents
where cancellation, ties and partial underflow happen. -/
def randomCalls (fmt : FloatFormat) : StateM UInt64 (List (Call (Model fmt))) := do
  let x ← randomWord fmt (← modifyGet splitmix).toNat.succ
  let x := if Model.isFinite x then x else Model.ofNatBits (x.toNatBits / 2)
  let ex := Model.expField x
  let y ← randomWord fmt ex
  let inverse ← randomWord fmt (2 * fmt.exponentBias - ex)
  let tiny ← randomWord fmt (fmt.exponentBias - ex)
  let huge ← randomWord fmt (3 * fmt.exponentBias - ex)
  let z ← randomWord fmt (ex + Model.expField inverse - fmt.exponentBias)
  return [.add x y, .sub x y, .mul x inverse, .mul x tiny, .mul x huge, .div x y, .div x tiny,
    .sqrt x, .fma x inverse z, .fma x tiny (Model.ofNatBits (z.toNatBits % 2 ^ fmt.fracWidth))]

/-- The counts of a run. -/
structure Tally where
  /-- Comparisons made. -/
  total : Nat := 0
  /-- Comparisons that failed. -/
  failed : Nat := 0

/-- Compare one call on every architecture and mode, and with the configured operation. -/
def compareCall (hardware : List (Hardware fmt))
    (configured : IEEERoundingMode → Call (Model fmt) → IEEEFloat.Bits (hardwareFormat fmt))
    (tally : Tally) (call : Call (Model fmt)) : IO Tally := do
  let mut tally := tally
  for hw in hardware do
    let same := configured hw.mode call == toHardware (call.outcome hw.mode).value
    tally := { tally with total := tally.total + 1 }
    unless agrees hw call && same do
      if tally.failed < 20 then
        let r := hw.run call
        let o := call.outcome hw.mode
        IO.eprintln s!"{hw.name}: {describe call}: hardware {r.1.toNat} {repr r.2}, \
          FloatLib {o.value.toNatBits} {repr o.status}, configured {same}"
      tally := { tally with failed := tally.failed + 1 }
  return tally

/-- Compare one format on the boundary tuples and on `count` rounds of random operands. -/
def compareFormat (fmt : FloatFormat) (name : String) (hardware : List (Hardware fmt))
    (configured : IEEERoundingMode → Call (Model fmt) → IEEEFloat.Bits (hardwareFormat fmt))
    (count : Nat) (seed : UInt64) : IO Nat := do
  let words := boundaryWords fmt
  let mut boundary : Tally := {}
  for x in words do
    boundary ← compareCall hardware configured boundary (.sqrt x)
    for y in words do
      for call in [Call.add x y, .sub x y, .mul x y, .div x y] do
        boundary ← compareCall hardware configured boundary call
      for z in words do
        boundary ← compareCall hardware configured boundary (.fma x y z)
  IO.println s!"{name}: {boundary.total} boundary comparisons, {boundary.failed} failed"
  let mut state := seed
  let mut random : Tally := {}
  for _ in [0:count] do
    let (calls, next) := randomCalls fmt state
    state := next
    for call in calls do
      random ← compareCall hardware configured random call
  IO.println s!"{name}: {random.total} random comparisons, {random.failed} failed"
  return boundary.failed + random.failed

/-- The comparison in binary16. -/
@[noinline] def compareBinary16 : Nat → UInt64 → IO Nat :=
  compareFormat .binary16 "binary16"
    (x86 x86Reference ++ aarch64 fun env => aarch64F16 env) (configured% Binary16)

/-- The comparison in bfloat16. -/
@[noinline] def compareBFloat16 : Nat → UInt64 → IO Nat :=
  compareFormat .bfloat16 "bfloat16"
    (x86 x86Reference ++ aarch64 aarch64Reference) (configured% BFloat16)

/-- The comparison in binary32. -/
@[noinline] def compareBinary32 : Nat → UInt64 → IO Nat :=
  compareFormat .binary32 "binary32"
    ((x86 fun rm => x86F32 rm) ++ aarch64 fun env => aarch64F32 env) (configured% Binary32)

/-- The comparison in binary64. -/
@[noinline] def compareBinary64 : Nat → UInt64 → IO Nat :=
  compareFormat .binary64 "binary64"
    ((x86 fun rm => x86F64 rm) ++ aarch64 fun env => aarch64F64 env) (configured% Binary64)

set_option maxHeartbeats 1000000 in
-- The wide kernels of the six configured operations take long to compile.
/-- The comparison in binary128. -/
@[noinline] def compareBinary128 : Nat → UInt64 → IO Nat :=
  compareFormat .binary128 "binary128"
    (aarch64 aarch64Reference) (configured% Binary128)

set_option maxHeartbeats 1000000 in
-- The wide kernels of the six configured operations take long to compile.
/-- The comparison in the 80-bit x87 format. -/
@[noinline] def compareX87 : Nat → UInt64 → IO Nat :=
  compareFormat x87Extended "x87"
    (x87) (configured% X87Extended)

/-- Compare every format, and count the comparisons that fail. -/
def compareAll (count : Nat) (seed : UInt64) : IO Nat := do
  let compare := [compareBinary16, compareBFloat16, compareBinary32, compareBinary64,
    compareBinary128, compareX87]
  return (← compare.mapM fun run => run count seed).sum

end FloatLib.HardwareFloat.Check

/-- Compare every format. The exit code is 1 when a comparison fails. -/
public def main (args : List String) : IO UInt32 := do
  let count := (args[0]?.bind String.toNat?).getD 2000
  let seed := UInt64.ofNat ((args[1]?.bind String.toNat?).getD 1)
  return if (← FloatLib.HardwareFloat.Check.compareAll count seed) == 0 then 0 else 1
