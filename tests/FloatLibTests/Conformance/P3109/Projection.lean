/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLib.Numerics.Executable.Conversion.Core
public meta import FloatLib.Floats.Formats.P3109.Conversion.Instances
public meta import FloatLib.Floats.Formats.P3109.Conversion.Runtime
public meta import FloatLib.Floats.Formats.P3109.Projection.Runtime
public meta import Mathlib.Algebra.GroupWithZero.Nat
public import FloatLib.Floats.Formats.P3109.Conversion.Proof

/-!
# P3109 projection regression matrix

These compiled checks exercise the parameterized projection kernel independently of its proof
layer. The small matrix covers every valid signedness, domain, bit width, precision, and code point
for `K = 3...10`. Larger descriptors use boundary samples, so validation stays quick and still
exercises arbitrary-width natural-number storage.

The mode checks include P3109's special `P = 1` nearest-even parity rule, to-odd rounding,
stochastic A/B/C, directed overflow, finite saturation, infinity propagation, unsigned negative
inputs, and inputs far below the least subnormal. Configured conversion checks exercise exact,
inexact, overflow, underflow, saturation, and special-value status through the ordinary shared
API.
-/

@[expose] public section

open FloatLib.Numerics
open FloatLib.Floats

namespace FloatLibTests.Conformance.P3109.Projection

open FloatLib

open FloatLib.Floats.Formats

/-!
The fixed rows below provide an independent anchor for the generated round-trip matrix. They
come from the working group's hexadecimal value tables for Binary6p1sf, Binary6p1uf, and
Binary6p5se at commit `aa9d236d7a31b38fbe43b703a0bfdfc3d8be5d45`:
<https://github.com/P3109/Public/tree/aa9d236d7a31b38fbe43b703a0bfdfc3d8be5d45/Value%20Tables/Hexadecimal/K6>.
-/

example :
    let format := P3109.Format.signed 6 1 .finite
    ([0x01, 0x1f, 0x21, 0x20].map fun bits =>
      format.decode (BitVec.ofNat 6 bits)) =
        [ .finite { negative := false, significand := 1, exponent := -15 }
        , .finite { negative := false, significand := 1, exponent := 15 }
        , .finite { negative := true, significand := 1, exponent := -15 }
        , .exceptional .nan ] := by
  decide +kernel

example :
    let format := P3109.Format.unsigned 6 1 .finite
    ([0x01, 0x20, 0x3e, 0x3f].map fun bits =>
      format.decode (BitVec.ofNat 6 bits)) =
        [ .finite { negative := false, significand := 1, exponent := -31 }
        , .finite { negative := false, significand := 1, exponent := 0 }
        , .finite { negative := false, significand := 1, exponent := 30 }
        , .exceptional .nan ] := by
  decide +kernel

example :
    let format := P3109.Format.signed 6 5 .extended
    ([0x01, 0x10, 0x1e, 0x1f, 0x20, 0x21, 0x3f].map fun bits =>
      format.decode (BitVec.ofNat 6 bits)) =
        [ .finite { negative := false, significand := 1, exponent := -4 }
        , .finite { negative := false, significand := 16, exponent := -4 }
        , .finite { negative := false, significand := 30, exponent := -4 }
        , .infinity false
        , .exceptional .nan
        , .finite { negative := true, significand := 1, exponent := -4 }
        , .infinity true ] := by
  decide +kernel

/-- Every valid descriptor with `3 ≤ K ≤ 10`, generated from the four defining parameters. -/
def smallFormats : List P3109.Format :=
  (List.range 8).flatMap fun widthOffset =>
    let bitWidth := widthOffset + 3
    (List.range bitWidth).flatMap fun precisionOffset =>
      let precision := precisionOffset + 1
      [.signed, .unsigned].flatMap fun signedness =>
        [.finite, .extended].filterMap fun domain =>
          P3109.Format.ofParameters? bitWidth precision signedness domain

/-- Number of stored words that change after exact decode and nearest-even projection. -/
def roundTripFailures (format : P3109.Format) : Nat :=
  (List.range format.modulus).countP fun bits =>
    let code := BitVec.ofNat format.bitWidth bits
    (format.projectCode {} (format.decode code)).toNat != bits

/-- The exhaustive small matrix contains 192 distinct valid descriptors. -/
example : smallFormats.length = 192 := by
  native_decide

/-- Every code point in every generated small descriptor round-trips exactly. -/
example : (smallFormats.map roundTripFailures).sum = 0 := by
  native_decide

/-- Representative arbitrary-width descriptors used by the sampled boundary sweep. -/
def wideFormats : List P3109.Format :=
  [ .signed 16 1 .finite,
    .unsigned 16 16 .extended,
    .signed 64 53 .extended,
    .unsigned 64 64 .finite,
    .signed 256 113 .extended,
    .unsigned 256 256 .extended,
    .signed 4096 113 .extended,
    .unsigned 4096 4096 .extended ]

/-- Semantically important code points without enumerating an arbitrary-width code space. -/
def boundaryCodes (format : P3109.Format) : List Nat :=
  [ 0,
    1,
    format.maxFiniteBits,
    format.positiveInfinityBits,
    format.nanBits,
    format.signBoundary,
    format.signBoundary + 1,
    format.modulus - 1 ]

/-- Number of sampled arbitrary-width code points that fail exact round-trip projection. -/
def boundaryRoundTripFailures (format : P3109.Format) : Nat :=
  (boundaryCodes format).countP fun bits =>
    let bounded := bits % format.modulus
    let code := BitVec.ofNat format.bitWidth bounded
    (format.projectCode {} (format.decode code)).toNat != bounded

/-- Boundary samples pass through descriptors as wide as 4096 bits. -/
example : (wideFormats.map boundaryRoundTripFailures).sum = 0 := by
  native_decide

/-- The report's named eight-bit descriptors have the field widths and biases their names give. -/
example :
    (P3109.Format.binary8p3se.exponentBits, P3109.Format.binary8p3se.exponentBias,
      P3109.Format.binary8p4se.exponentBits, P3109.Format.binary8p4se.exponentBias) =
      (5, 16, 4, 8) := by
  decide

/-- Six-bit, one-bit-precision signed finite profile used for tie-rule checks. -/
def binary6p1sf : P3109.Format :=
  .signed 6 1 .finite

/-- Six-bit, five-bit-precision signed extended profile used for overflow checks. -/
def binary6p5se : P3109.Format :=
  .signed 6 5 .extended

/-- Six-bit, five-bit-precision unsigned extended profile used for negative-input checks. -/
def binary6p5ue : P3109.Format :=
  .unsigned 6 5 .extended

/-- Project a finite dyadic and expose the resulting code for concise mode checks. -/
def projectFiniteBits
    (format : P3109.Format)
    (policy : P3109.ProjectionPolicy)
    (value : Numerics.Dyadic) : Nat :=
  (format.projectCode policy (.finite value)).toNat

/-! ## Precision before saturation or encoding -/

private def precisionRecords (format : P3109.Format) (mode : P3109.RoundingMode)
    (value : Numerics.Dyadic) : Numerics.Dyadic × Numerics.Dyadic :=
  (format.roundFiniteToPrecision mode value, format.roundFiniteRatToPrecision mode value.toRat)

/-- Both kernels erase the stored sign and exponent of a zero input. -/
example : precisionRecords binary6p1sf .down ⟨true, 0, 37⟩ = (.zero, .zero) := by
  decide +kernel

/-- A nonzero negative input can round to canonical zero toward positive infinity. -/
example : precisionRecords (.signed 8 4 .extended) .up ⟨true, 1, -24⟩ = (.zero, .zero) := by
  decide +kernel

/-- At precision one, the lower code at the first normal quantum is odd. Both kernels select
significand two without renormalizing the exponent. -/
example : precisionRecords binary6p1sf .nearest ⟨false, 3, -16⟩ =
    (⟨false, 2, -15⟩, ⟨false, 2, -15⟩) := by
  decide +kernel

/-- A zero-width word is valid. At half a quantum its only value sends stochastic B upward,
but C rounds the fraction to the even integer zero and stays at the lower endpoint. -/
example :
    let input : Numerics.Dyadic := ⟨false, 3, -16⟩
    let word := P3109.RandomBits.ofNat 0 0
    precisionRecords binary6p1sf (.stochasticB word) input =
        (⟨false, 2, -15⟩, ⟨false, 2, -15⟩) ∧
      precisionRecords binary6p1sf (.stochasticC word) input =
        (⟨false, 1, -15⟩, ⟨false, 1, -15⟩) := by
  decide +kernel

/-- At `P = 1`, nearest-even uses code parity rather than significand parity. -/
example :
    projectFiniteBits binary6p1sf {}
      { negative := false, significand := 3, exponent := -16 } = 2 := by
  native_decide

/-- To-odd keeps the odd lower code at the same `P = 1` tie. -/
example :
    projectFiniteBits binary6p1sf { rounding := .toOdd }
      { negative := false, significand := 3, exponent := -16 } = 1 := by
  native_decide

/-- To-odd moves upward when the lower `P = 1` code is even. -/
example :
    projectFiniteBits binary6p1sf { rounding := .toOdd }
      { negative := false, significand := 3, exponent := -15 } = 3 := by
  native_decide

/-- Each stochastic variant can select the lower endpoint with the supplied random bits. -/
example :
    [ P3109.RoundingMode.stochasticA (.ofNat 2 0),
      .stochasticB (.ofNat 2 0),
      .stochasticC (.ofNat 2 0) ].map
        (fun rounding =>
          projectFiniteBits binary6p1sf { rounding }
            { negative := false, significand := 3, exponent := -16 }) =
      [1, 1, 1] := by
  native_decide

/-- Each stochastic variant can select the upper endpoint with the supplied random bits. -/
example :
    [ P3109.RoundingMode.stochasticA (.ofNat 2 3),
      .stochasticB (.ofNat 2 3),
      .stochasticC (.ofNat 2 3) ].map
        (fun rounding =>
          projectFiniteBits binary6p1sf { rounding }
            { negative := false, significand := 3, exponent := -16 }) =
      [2, 2, 2] := by
  native_decide

/-- No-saturation nearest rounding maps positive overflow to infinity in an extended profile. -/
example :
    projectFiniteBits binary6p5se {}
      { negative := false, significand := 1, exponent := 1 } =
      binary6p5se.positiveInfinityBits := by
  native_decide

/-- Finite saturation clamps the same overflow to the largest finite datum. -/
example :
    projectFiniteBits binary6p5se { saturation := .finite }
      { negative := false, significand := 1, exponent := 1 } =
      binary6p5se.maxFiniteBits := by
  native_decide

/-- Directed no-saturation overflow keeps a finite endpoint when the P3109 report requires it. -/
example :
    projectFiniteBits binary6p5se { rounding := .towardZero }
      { negative := false, significand := 1, exponent := 1 } =
      binary6p5se.maxFiniteBits := by
  native_decide

/-- Unsigned no-saturation projection maps a negative finite result to NaN. -/
example :
    projectFiniteBits binary6p5ue {}
      { negative := true, significand := 1, exponent := 0 } =
      binary6p5ue.nanBits := by
  native_decide

/-- Directed projection toward zero clamps a negative unsigned input to zero. -/
example :
    projectFiniteBits binary6p5ue { rounding := .towardZero }
      { negative := true, significand := 1, exponent := 0 } = 0 := by
  native_decide

/-! ## Inputs far below the least subnormal

Rounding reads half a quantum from the top discarded bit and builds no power of two, so an input
whose exponent lies `10^30` below the quantum is as quick as one next to it. The values come from
the report's formula: every input below half of the least subnormal `2^-10` of `binary8p4se` goes
to zero, except where the mode moves it away from zero (`up` for a positive input, `down` for a
negative one, and `toOdd`, whose odd neighbour is the least subnormal). -/

/-- The six deterministic modes and the three stochastic ones with the four-bit word 15. -/
def allModes : List P3109.RoundingMode :=
  [.towardZero, .up, .down, .nearestAway, .nearest, .toOdd,
    .stochasticA (.ofNat 4 15), .stochasticB (.ofNat 4 15), .stochasticC (.ofNat 4 15)]

#guard allModes.map (fun rounding => projectFiniteBits .binary8p4se { rounding }
    ⟨false, 3, -4400000000⟩) == [0, 1, 0, 0, 0, 1, 0, 0, 0]

#guard allModes.map (fun rounding => projectFiniteBits .binary8p4se { rounding }
    ⟨true, 3, -(10 ^ 30 : Int)⟩) == [0, 0, 129, 0, 0, 129, 0, 0, 0]

-- A significand of 5001 bits that is exactly half of the least subnormal is a tie, and one more
-- is above it.
#guard [P3109.RoundingMode.nearest, .nearestAway, .towardZero].map (fun rounding =>
    projectFiniteBits .binary8p4se { rounding } ⟨false, 2 ^ 5000, -5011⟩) == [0, 1, 0]

#guard [P3109.RoundingMode.nearest, .nearestAway, .towardZero].map (fun rounding =>
    projectFiniteBits .binary8p4se { rounding } ⟨false, 2 ^ 5000 + 1, -5011⟩) == [1, 1, 0]

-- The least code of the valid descriptor `(40, 1, unsigned, finite)` is `2^(1 - 2^39)`, and
-- converting it to `binary8p4se` gives zero, or the least subnormal toward positive infinity.
#guard [P3109.RoundingMode.nearest, .up].map (fun rounding =>
    (P3109.Format.binary8p4se.projectCode { rounding }
      ((P3109.Format.unsigned 40 1 .finite).decode 1)).toNat) == [0, 1]

/-! ## Configured conversion and truthful status -/

/-- Configured carrier used to exercise the shared scalar conversion interface. -/
abbrev Binary6p5seValue :=
  ExecFloat.P3109 binary6p5se

/-- Exact rational conversion preserves both the value and an all-clear status. -/
example :
    let outcome :=
      ExecFloat.convert (target := Binary6p5seValue) (3 / 16 : Rat)
    outcome.value?.map ExecFloat.P3109.Conversion.decodeRat =
        some (.finite (3 / 16)) ∧
      outcome.status? = some {} := by
  native_decide

/-- `toRat?` reads a value back as an exact rational, with no reading for NaN or infinity. -/
example :
    (.ofRat (3 / 16) : Binary6p5seValue).toRat? = some (3 / 16) ∧
      (ExecFloat.P3109.nan : Binary6p5seValue).toRat? = none ∧
      (ExecFloat.P3109.positiveInfinity : Binary6p5seValue).toRat? = none := by
  decide +kernel

/-- A non-grid rational reports inexact without reporting overflow or underflow. -/
example :
    let outcome :=
      ExecFloat.convert (target := Binary6p5seValue) (1 / 3 : Rat)
    outcome.status?.map (fun status =>
        (status.inexact, status.overflow, status.underflow)) =
      some (true, false, false) := by
  native_decide

/-- A nonzero value below the least positive datum reports underflow and inexact. -/
example :
    let outcome :=
      ExecFloat.convert (target := Binary6p5seValue) (1 / 100 : Rat)
    outcome.status?.map (fun status =>
        (status.inexact, status.underflow)) =
      some (true, true) := by
  native_decide

/-- Finite saturation reports the exact overflow and the endpoint clamp separately. -/
example :
    let outcome :=
      ExecFloat.convert (target := Binary6p5seValue) (2 : Rat)
        (context := .finite)
    outcome.value?.map ExecFloat.P3109.toNatBits =
        some binary6p5se.maxFiniteBits ∧
      outcome.status?.map (fun status =>
        (status.inexact, status.overflow, status.saturated)) =
      some (true, true, true) := by
  native_decide

/-- Preserved infinity is successful and does not claim a special-value mapping. -/
example :
    let outcome :=
      ExecFloat.P3109.Conversion.run
        (format := binary6p5se)
        {}
        (.infinity false)
    outcome.value?.map ExecFloat.P3109.toNatBits =
        some binary6p5se.positiveInfinityBits ∧
      outcome.status?.map (fun status =>
        (status.saturated, status.mappedSpecial)) =
      some (false, false) := by
  native_decide

end FloatLibTests.Conformance.P3109.Projection
