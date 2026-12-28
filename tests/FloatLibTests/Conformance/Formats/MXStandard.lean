/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.Block.CodedDot
public import FloatLib.Floats.Formats.OCP.MX.Standard.Conversion
public import FloatLib.Floats.Formats.OCP.MX.Standard.ErrorBounds
public import FloatLib.Floats.Formats.OCP.MX.Standard.Representable
public import FloatLibTests.Accounting
meta import FloatLib.Floats.Formats.OCP.MX.Standard.Conversion

/-!
# OCP MX 1.0 conversion and dot-product regressions

Fixed endpoint and midpoint expectations come from the OFP8 1.0 and MX 1.0 encodings.
Complete FP6 and asymmetric INT8 decoding checks use independent rational tables. Block checks
exercise the standard 32-element blocks as stored tensors of the general block format: NaN scales,
signed zero, mixed-profile dots, and cancellation of products larger than binary32 before the
single final rounding. The conversion flags are checked on both sides of the overflow threshold of
each of the six profiles, across two blocks one of which has the NaN scale, and on a negative zero
in MXINT8. Exact decoding in binary32 is applied to a stored tensor, and a tensor just outside each
bound of its hypotheses is checked to be inexact.

References:
<https://www.opencompute.org/documents/ocp-microscaling-formats-mx-v1-0-spec-final-pdf>,
<https://www.opencompute.org/documents/ocp-8-bit-floating-point-specification-ofp8-revision-1-0-2023-12-01-pdf-1>.

Reference: OCP 8-bit Floating Point Specification (OFP8), revision 1.0, §5.1; OCP Microscaling
Formats (MX) Specification v1.0, §§5.2–5.4 and 6.1–6.3.
-/

@[expose] public section

set_option compiler.extract_closed false

namespace FloatLibTests.Conformance.Formats.MXStandard

open FloatLib.Numerics
open FloatLib.Floats.Formats
open FloatLib.Floats.Formats.OCP.MX
open Standard FloatLibTests.Accounting

/-- Quantize a rational scalar and expose its element code. -/
def scalar (profile : Profile) (overflow : OverflowMode) (value : Rat) : Nat :=
  (Element.quantize profile (.finite (SignedRat.ofRat value)) overflow).toNat

/-- Normative scalar overflow, saturation, ties, signed zero, and E8M0 endpoints. -/
def scalarFailures : Thunk Nat := ⟨fun _ => countFailures
  [ scalar .e4m3 .native 464 == 126
  , scalar .e4m3 .native 465 == 127
  , scalar .e4m3 .saturate 1000 == 126
  , scalar .e4m3 .native (-464) == 254
  , scalar .e4m3 .native (-465) == 255
  , scalar .e4m3 .native (-896) == 255
  , (Element.quantize .e4m3 (.infinity true) (overflow := .native)).toNat == 255
  , scalar .e5m2 .native 61439 == 123
  , scalar .e5m2 .native 61440 == 124
  , scalar .e5m2 .saturate 61440 == 123
  , scalar .e5m2 .native (-61440) == 252
  , scalar .e2m1 .saturate 5 == 6
  , scalar .e2m1 .saturate 100 == 7
  , scalar .e2m3 .saturate 100 == 31
  , scalar .e3m2 .saturate 100 == 31
  , scalar .int8 .saturate (-2) == 128
  , scalar .int8 .saturate 2 == 127
  , (Element.quantize .e2m1 (.finite SignedRat.negZero)).toNat == 8
  , (Element.quantize .e5m2 (.infinity true)).toNat == 251
  , (Element.quantize .e5m2 (.infinity true) (overflow := .native)).toNat == 252
  , E8M0.exponent? (E8M0.ofNatBits 0) == some (-127)
  , E8M0.exponent? (E8M0.ofNatBits 254) == some 127
  , E8M0.exponent? (E8M0.ofNatBits 255) == none ]⟩

/-- Positive E2M3 values in units of 1/8. The sign is bit 5. -/
def e2m3Numerators : Array Nat :=
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60]

/-- Positive E3M2 values in units of 1/16. The sign is bit 5. -/
def e3m2Numerators : Array Nat :=
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 20, 24, 28,
    32, 40, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320, 384, 448]

/-- Compare every FP6 code against an independent positive-magnitude table. -/
def fp6Failures (profile : Profile) (table : Array Nat) (denominator : Rat) : Nat :=
  countWhereFailures (List.range 64) fun code =>
    let magnitude : Rat := table[code % 32]! / denominator
    let expected := if code < 32 then magnitude else -magnitude
    decide (Element.toRat? (profile := profile) (BitVec.ofNat profile.width code) =
      some expected)

/-- Every FP6 and MX INT8 code has the independently tabulated numerical value. -/
def decodeFailures : Thunk Nat := ⟨fun _ =>
  fp6Failures .e2m3 e2m3Numerators 8 + fp6Failures .e3m2 e3m2Numerators 16 +
    countWhereFailures (List.range 256) fun (code : Nat) =>
      let integer : Int := if code < 128 then (code : Int) else (code : Int) - 256
      decide (Element.toRat? (profile := .int8) (BitVec.ofNat 8 code) =
        some ((integer : Rat) / 64))⟩

/-- The block shape of one standard block: 32 elements in one group. -/
abbrev oneBlock : Fin 32 → Unit := fun _ => ()

/-- Form a standard 32-element block with the scale code and one element code in every lane. -/
def constantBlock (profile : Profile) (scale code : Nat) :
    Block.Tensor (format oneBlock profile) where
  scales := (fun _ => E8M0.ofNatBits scale, ())
  elements _ := BitVec.ofNat profile.width code

/-- Three standard blocks: positions are pairs of a block and a lane. -/
abbrev threeBlocks : Fin 3 × Fin 32 → Fin 3 := Prod.fst

/-- The positions of three blocks, block by block. -/
def threeBlockOrder : List (Fin 3 × Fin 32) :=
  (List.finRange 3).flatMap fun block => (List.finRange 32).map fun lane => (block, lane)

/-- Standard block conversion and one-rounding accumulation across lanes and blocks. -/
def blockFailures : Thunk Nat := ⟨fun _ =>
  let ones := constantBlock .int8 127 64
  let left := constantBlock .e2m1 128 2
  let right := constantBlock .int8 126 64
  let negativeZeros := constantBlock .e2m1 128 8
  let nanBlock := constantBlock .int8 255 0
  let alternatingLeft : Block.Tensor (format oneBlock .e2m1) :=
    { scales := (fun _ => E8M0.ofNatBits 128, ())
      elements := fun lane => if lane.val % 2 = 0 then 2 else 4 }
  let alternatingRight : Block.Tensor (format oneBlock .int8) :=
    { scales := (fun _ => E8M0.ofNatBits 126, ())
      elements := fun lane => if lane.val % 2 = 0 then 64 else 128 }
  let largeLeft : Block.Tensor (format threeBlocks .int8) :=
    { scales := (fun block => E8M0.ofNatBits (if block.val = 1 then 127 else 254), ())
      elements := fun position => if position.1.val = 2 then 192 else 64 }
  let largeRight : Block.Tensor (format threeBlocks .int8) :=
    { scales := (fun block => E8M0.ofNatBits (if block.val = 1 then 127 else 254), ())
      elements := fun _ => 64 }
  let lanes := List.finRange 32
  let input : Fin 32 → SignedRat := fun _ => SignedRat.ofRat 1
  let converted := (format oneBlock .e2m1).quantize (policy oneBlock .e2m1) input
  countFailures
    [ decide ((left.decode 0).finite?.map SignedRat.value = some 2)
    , decide ((negativeZeros.decode 0).finite? = some SignedRat.negZero)
    , decide ((constantBlock .e2m1 255 0).decode 0 = .exceptional .nan)
    , decide (converted.scales.1 () = E8M0.ofNatBits 125)
    , (converted.elements 0).toNat == 6
    , decide ((converted.decode 0).finite?.map SignedRat.value = some 1)
    , decide (converted.value 0 = 1)
    , (OCP.MX.Dot .binary32 left right lanes).toNatBits == 0x42000000
    , (OCP.MX.Dot .binary32 alternatingLeft alternatingRight lanes).toNatBits == 0xc2400000
    , (OCP.MX.Dot .binary32 largeLeft largeRight threeBlockOrder).toNatBits == 0x42000000
    , (OCP.MX.DotGeneral .binary32 largeLeft largeRight
        ((List.finRange 3).map fun block =>
          (List.finRange 32).map fun lane => (block, lane))).toNatBits == 0x42000000
    , (OCP.MX.Dot .binary32 ones nanBlock lanes).isNaN
    , (OCP.MX.Dot .binary32 ones ones []).toNatBits == 0 ]⟩

/-- Flags of the OCP MX conversion of a finite vector under the scale-selection policy
`selection`. -/
meta def flags {n : ℕ} {γ : Type} (group : Fin n → γ) (profile : Profile)
    (overflow : OverflowMode) (selection : Block.Policy (Fin n) γ) (x : List SignedRat) :
    FloatLib.Floats.ExecFloat.ConversionStatus :=
  match Standard.Conversion.run group profile overflow selection
      (.finite fun i => x.getD i.val (SignedRat.ofRat 0)) with
  | .success _ status => status
  | .failure _ => { invalid := true }

/-- The rationals of a list as signed rationals. -/
meta def ofRats (x : List ℚ) : List SignedRat :=
  x.map SignedRat.ofRat

/-- Flags of the OCP MX conversion of a rational vector at the supplied scale `1`. -/
meta def flagsAtOne (profile : Profile) (overflow : OverflowMode) (x : List ℚ) :
    FloatLib.Floats.ExecFloat.ConversionStatus :=
  flags (fun _ : Fin 2 => ()) profile overflow [Block.Selection.supplied fun _ => 1] (ofRats x)

-- OFP8 1.0, §5.2.1, and MX 1.0, §5.3: overflow is decided after rounding. At the scale `2 ^ 0`,
-- E4M3 rounds the midpoint 464 to the even 448 without an overflow; 465 overflows, to NaN under
-- OVF and to 448 under SAT, which saturates.
#guard flags (fun _ : Fin 2 => ()) .e4m3 .native (policy (fun _ => ()) .e4m3)
  (ofRats [464, 1]) == { inexact := true }
#guard flags (fun _ : Fin 2 => ()) .e4m3 .native (policy (fun _ => ()) .e4m3)
  (ofRats [465, 1]) == { inexact := true, overflow := true }
#guard flags (fun _ : Fin 2 => ()) .e4m3 .saturate (policy (fun _ => ()) .e4m3)
  (ofRats [465, 1]) == { inexact := true, overflow := true, saturated := true }

-- E2M1 rounds 13/2 to 6; 7, the midpoint of 6 and 8, rounds to the even 8 and saturates at 6.
#guard flags (fun _ : Fin 2 => ()) .e2m1 .saturate (policy (fun _ => ()) .e2m1)
  (ofRats [13 / 2, 1]) == { inexact := true }
#guard flags (fun _ : Fin 2 => ()) .e2m1 .saturate (policy (fun _ => ()) .e2m1)
  (ofRats [7, 1]) == { inexact := true, overflow := true, saturated := true }

-- MXINT8 at the supplied scale `1`: the midpoint 255/128 rounds to the even 2 and saturates at
-- 127/64, the midpoint -257/128 rounds to the even -2, which INT8 holds, and -129/64 overflows.
#guard flagsAtOne .int8 .saturate [255 / 128, 0] ==
  { inexact := true, overflow := true, saturated := true }
#guard flagsAtOne .int8 .saturate [-257 / 128, 0] == { inexact := true }
#guard flagsAtOne .int8 .saturate [-129 / 64, 0] ==
  { inexact := true, overflow := true, saturated := true }

-- The other midpoints at the scale `1`: E5M2 rounds 60000 to 57344, and 61440, the midpoint of
-- 57344 and `2 ^ 16`, overflows, to an infinity under OVF. E3M2 rounds 29 to 28 and overflows at
-- 30, and saturates under OVF as under SAT. E2M3 rounds 7.7 to 7.5 and overflows at 7.75.
#guard flagsAtOne .e5m2 .saturate [60000, 0] == { inexact := true }
#guard flagsAtOne .e5m2 .saturate [61440, 0] ==
  { inexact := true, overflow := true, saturated := true }
#guard flagsAtOne .e5m2 .native [-61440, 0] == { inexact := true, overflow := true }
#guard flagsAtOne .e3m2 .saturate [29, 0] == { inexact := true }
#guard flagsAtOne .e3m2 .saturate [30, 0] ==
  { inexact := true, overflow := true, saturated := true }
#guard flagsAtOne .e3m2 .native [-30, 0] ==
  { inexact := true, overflow := true, saturated := true }
#guard flagsAtOne .e2m3 .saturate [77 / 10, 0] == { inexact := true }
#guard flagsAtOne .e2m3 .saturate [31 / 4, 0] ==
  { inexact := true, overflow := true, saturated := true }

-- MX 1.0, §5.1: blocks are independent. Block 0 asks for the exponent 128 and gets the NaN scale;
-- in block 1, 480 saturates at 448 and 1/1024, the midpoint of 0 and 2^-9, is stored as zero.
#guard flags (fun i : Fin 4 => decide (2 ≤ i.val)) .e4m3 .saturate
  (policy (fun i : Fin 4 => decide (2 ≤ i.val)) .e4m3) (ofRats [2 ^ 136, 0, 480, 1 / 1024]) ==
    { inexact := true, overflow := true, underflow := true, saturated := true }

-- MXINT8 has one zero, and storing a negative zero there is exact.
#guard flags (fun _ : Fin 2 => ()) .int8 .saturate (policy (fun _ => ()) .int8)
  [SignedRat.ofRat 1, SignedRat.negZero] == {}

/-! ## Exact decoding in a binary format

The theorems of `Standard.Representable` at binary32, and for each bound that
`Tensor.toRat?_ofRat_decode` puts on the fraction bits, the least subnormal and the range, a stored
tensor that breaks this bound alone and whose value the format doesn't hold. -/

open BinaryInterchange in
/-- Every finite binary32-range value of an MX tensor is a binary32 value. -/
example {ι γ : Type} {group : ι → γ} {profile : Profile} {overflow : OverflowMode}
    (t : Block.Tensor (format group profile overflow)) (i : ι) {v : SignedRat}
    (h : t.decode i = .finite v)
    (hrange : |(v.value : ℝ)| ≤ Model.toReal (Model.posMaxFinite .binary32)) :
    Model.toRat? (Model.ofRat .binary32 v.value) = some v.value :=
  Tensor.toRat?_ofRat_decode (by decide) (by decide) (by decide) t i h hrange

/-- One element word stored at one shared scale. -/
private def stored (profile : Profile) (scale : E8M0) (word : Element profile) :
    Block.Tensor (format (fun _ : Fin 1 => ()) profile) where
  scales := (fun _ => scale, ())
  elements _ := word

/-- Whether `value` is at most the largest finite value of `fmt` in magnitude. -/
private def inRange (fmt : BinaryInterchange.FloatFormat) (value : Rat) : Bool :=
  (BinaryInterchange.Model.toRat? (BinaryInterchange.Model.posMaxFinite fmt)).any (|value| ≤ ·)

/-- Whether converting `value` to `fmt` loses nothing. -/
private def exactIn (fmt : BinaryInterchange.FloatFormat) (value : Rat) : Bool :=
  BinaryInterchange.Model.toRat? (BinaryInterchange.Model.ofRat fmt value) == some value

-- The least positive value of any profile, the E5M2 subnormal `2 ^ (-16)` at the scale
-- `2 ^ (-127)`, is a binary32 subnormal. Bfloat16 has the precision and the range for it, but its
-- least subnormal is `2 ^ (-133)`.
example : (stored .e5m2 (E8M0.ofNatBits 0) 1).decode 0 =
    .finite (SignedRat.ofRat (2 ^ (-143 : Int))) := by decide +kernel
example : inRange .binary32 (2 ^ (-143 : Int)) ∧ exactIn .binary32 (2 ^ (-143 : Int)) := by
  decide +kernel
example : BinaryInterchange.Model.toRat? (BinaryInterchange.Model.mul
    (BinaryInterchange.Model.ofRat .binary32 (2 ^ (-16 : Int)))
    (BinaryInterchange.Model.ofRat .binary32 (2 ^ (-127 : Int)))) = some (2 ^ (-143 : Int)) :=
  Tensor.toRat?_mul_decode_binary32 (stored .e5m2 (E8M0.ofNatBits 0) 1) 0
    (v := SignedRat.ofRat (2 ^ (-143 : Int))) (by decide +kernel)
    (by
      rw [BinaryInterchange.Model.Algebraic.toReal_of_toRat?_eq_some
        (q := (2 ^ 24 - 1) * 2 ^ 104) (by decide +kernel), ← Rat.cast_abs, Rat.cast_le]
      decide +kernel)
    (by decide +kernel) (by decide +kernel)
example : BinaryInterchange.FloatFormat.bfloat16.isIEEE ∧
    6 ≤ BinaryInterchange.FloatFormat.bfloat16.fracWidth ∧
    inRange .bfloat16 (2 ^ (-143 : Int)) ∧ ¬ exactIn .bfloat16 (2 ^ (-143 : Int)) := by
  decide +kernel

/-- Binary64's exponent field with `fracWidth` fraction bits. -/
private def withFraction (fracWidth : Nat) (h : 0 < fracWidth) : BinaryInterchange.FloatFormat :=
  { BinaryInterchange.FloatFormat.binary64 with fracWidth := fracWidth, fracWidth_pos := h }

-- The INT8 value `127 / 64` needs 6 fraction bits.
example : (stored .int8 (E8M0.ofNatBits 127) 127).decode 0 =
    .finite (SignedRat.ofRat (127 / 64)) := by decide +kernel
example : (withFraction 5 (by decide)).isIEEE ∧
    (withFraction 5 (by decide)).minSubnormalExponent ≤ -143 ∧
    inRange (withFraction 5 (by decide)) (127 / 64) ∧
    ¬ exactIn (withFraction 5 (by decide)) (127 / 64) ∧
    exactIn (withFraction 6 (by decide)) (127 / 64) := by decide +kernel

-- The largest E5M2 value at the largest scale is beyond binary32.
example : (stored .e5m2 (E8M0.ofNatBits 254) 123).decode 0 =
    .finite (SignedRat.ofRat (57344 * 2 ^ 127)) := by decide +kernel
example : ¬ inRange .binary32 (57344 * 2 ^ 127) ∧ ¬ exactIn .binary32 (57344 * 2 ^ 127) := by
  decide +kernel

/-- Conversion and dot-product failure count included in the core executable suite. -/
def totalFailures : Thunk Nat := ⟨fun _ =>
  scalarFailures.get + decodeFailures.get + blockFailures.get⟩

/-- Report the standard MX checks separately from nominal low-bit packaging. -/
def report : Thunk ReportSection := ⟨fun _ =>
  let failures := totalFailures.get
  { title := "OCP MX standard conversion and dots"
    body := s!"TOTAL: {failures}"
    failures }⟩

end FloatLibTests.Conformance.Formats.MXStandard
