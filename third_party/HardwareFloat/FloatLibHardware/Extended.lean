/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLibHardware.Architectures
public import FloatLibHardware.Value
public import IEEEFloat.Explicit

import IEEEFloat.Theory.Explicit

/-!
# Encodings with an explicit integer bit, and the x87 format

The 80-bit words of the x87 unit store the integer bit of the significand. FloatLib, like every
IEEE interchange format, leaves it implicit, so the FloatLib format with the values of x87 is
`x87Extended`, with 15 exponent bits, 63 fraction bits and words of 79 bits.

For any format, `toExplicit` inserts the integer bit into a word, and `ofExplicit?` reads an
explicit encoding as an x87 instruction reads its operand:

* a canonical encoding, whose integer bit is the implied one, is the word without that bit. These
  encodings and the FloatLib values correspond one to one (`toExplicit_ofExplicit?_iff`);
* a pseudo-denormal (exponent field 0, integer bit 1) is read as the normal number with exponent
  field 1 and the same fraction, which has the same value. FloatLib has the value but not the
  second encoding, so the word is not recovered;
* an unnormal, a pseudo-infinity or a pseudo-NaN (exponent field not 0, integer bit 0) has no
  FloatLib counterpart. `ofExplicit?` is `none` exactly there (`ofExplicit?_eq_none_iff`), and the
  agreement theorems do not cover those operands.

`Operations.runExplicit` lifts a table of operations to explicit encodings, and
`runExplicit_agrees` lifts its agreement with FloatLib. The pinned tag of lean-hardware-float has
the x87 format, its policy and its encodings, but no arithmetic on them, so this lifting is ours.
It follows the instructions: operands are read as above, the result is canonical, and an operand
that cannot be read gives the default NaN with invalid.
-/

@[expose] public section

namespace FloatLib.HardwareFloat

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model (IEEERoundingMode)
open IEEEFloat (XBits)

variable {fmt : FloatFormat}

/-! ## Encodings -/

/-- The encoding of a FloatLib value with an explicit integer bit. -/
def toExplicit (x : Model fmt) : XBits (hardwareFormat fmt) := XBits.ofCanon (toHardware x)

/-- The FloatLib value that an instruction reads from an encoding with an explicit integer bit, if
the encoding is supported. -/
def ofExplicit? (b : XBits (hardwareFormat fmt)) : Option (Model fmt) :=
  b.operand.map fun operand => ofHardware operand.1

/-- A value is recovered from its explicit encoding. -/
@[simp] theorem ofExplicit?_toExplicit (x : Model fmt) : ofExplicit? (toExplicit x) = some x := by
  simp [ofExplicit?, toExplicit, XBits.operand_ofCanon]

/-- Distinct values have distinct explicit encodings. -/
theorem toExplicit_injective : Function.Injective (toExplicit (fmt := fmt)) := fun x y h => by
  simpa using congrArg ofExplicit? h

/-- The explicit encodings of FloatLib values are the canonical ones. -/
theorem exists_toExplicit_iff (b : XBits (hardwareFormat fmt)) :
    (∃ x : Model fmt, toExplicit x = b) ↔ b.isCanonical = true := by
  rw [IEEEFloat.isCanonical_iff]
  exact ⟨fun ⟨x, hx⟩ => ⟨toHardware x, hx.symm⟩, fun ⟨w, hw⟩ => ⟨ofHardware w, hw.symm⟩⟩

/-- An encoding is recovered from the value it is read as exactly when it is canonical. -/
theorem toExplicit_ofExplicit?_iff (b : XBits (hardwareFormat fmt)) :
    (ofExplicit? b).map toExplicit = some b ↔ b.isCanonical = true := by
  rw [← exists_toExplicit_iff]
  constructor
  · intro h
    obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.mp h
    exact ⟨x, hx⟩
  · rintro ⟨x, rfl⟩
    simp

/-- The encodings without a FloatLib counterpart are the unnormals, the pseudo-infinities and the
pseudo-NaNs. -/
theorem ofExplicit?_eq_none_iff (b : XBits (hardwareFormat fmt)) :
    ofExplicit? b = none ↔
      b.cls = .unnormal ∨ b.cls = .pseudoInfinity ∨ b.cls = .pseudoNaN := by
  rw [ofExplicit?, Option.map_eq_none_iff, XBits.operand_eq_none_iff]
  cases b.cls <;> simp [IEEEFloat.XClass.isUnsupported]

/-- A pseudo-denormal is read as a normal number with the smallest exponent. -/
theorem ofExplicit?_of_pseudoDenormal {b : XBits (hardwareFormat fmt)}
    (hb : b.cls = .pseudoDenormal) :
    ofExplicit? b = some (ofHardware (IEEEFloat.Bits.ofFields b.sign 1 b.frac)) := by
  rw [ofExplicit?, (XBits.operand_eq_some_true_iff b _).mpr ⟨hb, rfl⟩]
  rfl

/-- **Explicit encodings keep the value.** An encoding has the exact value of the FloatLib number
that it is read as, for canonical encodings and pseudo-denormals alike. -/
theorem toRat?_of_ofExplicit? (h : fmt.isIEEE = true) {b : XBits (hardwareFormat fmt)}
    {x : Model fmt} (hx : ofExplicit? b = some x) : b.toRat? = Model.toRat? x := by
  obtain ⟨⟨w, d⟩, hw, rfl⟩ := Option.map_eq_some_iff.mp hx
  rw [XBits.toRat?_of_operand hw, ← toRat?_toHardware h, toHardware_ofHardware]

/-- The explicit encoding of a value has that value. -/
theorem toRat?_toExplicit (h : fmt.isIEEE = true) (x : Model fmt) :
    (toExplicit x).toRat? = Model.toRat? x :=
  toRat?_of_ofExplicit? h (ofExplicit?_toExplicit x)

/-! ## Operations -/

/-- Run a call on explicit encodings: read the operands, run the table and insert the integer bit
into the result. If an operand cannot be read, the result is `nan` with invalid. The flag for a
subnormal operand, which `Agrees` does not compare, is the one of the table: it does not report
that an operand was a pseudo-denormal. -/
def Operations.runExplicit (ops : Operations fmt) (nan : IEEEFloat.Bits (hardwareFormat fmt))
    (call : Call (XBits (hardwareFormat fmt))) :
    XBits (hardwareFormat fmt) × IEEEFloat.Flags :=
  match call.traverse fun b => b.operand.map Prod.fst with
  | some call => (XBits.ofCanon (ops.run call).1, (ops.run call).2)
  | none => (XBits.ofCanon nan, { invalid := true })

/-- **Agreement carries over to explicit encodings.** When every operand of a call can be read, the
result is the canonical encoding of a word, and that word and the flags agree with FloatLib if the
table does. -/
theorem runExplicit_agrees {ops : Operations fmt} {nan : IEEEFloat.Bits (hardwareFormat fmt)}
    {t : IEEEFloat.Tininess} {zeroInfInvalid : Bool} {mode : IEEERoundingMode}
    {call : Call (XBits (hardwareFormat fmt))} {read : Call (Model fmt)}
    (hagree : OperationsAgree t zeroInfInvalid mode ops)
    (hread : call.traverse ofExplicit? = some read) :
    ∃ r, ops.runExplicit nan call = (XBits.ofCanon r.1, r.2) ∧
      CallAgrees t zeroInfInvalid mode r read := by
  refine ⟨_, ?_, hagree.call read⟩
  have hcomp : (fun b : XBits (hardwareFormat fmt) => b.operand.map Prod.fst) =
      fun b => (ofExplicit? b).map toHardware := by
    funext b
    simp [ofExplicit?, Option.map_map, Function.comp_def]
  rw [Operations.runExplicit, hcomp, Call.traverse_map_comp, hread]
  rfl

/-! ## The x87 format -/

/-- The FloatLib format with the values of the 80-bit x87 format: 15 exponent bits and 63 fraction
bits. FloatLib stores it in 79 bits, without the integer bit. -/
abbrev x87Extended : FloatFormat := .ieee 15 63

/-- The configured FloatLib type with the values of the 80-bit x87 format. -/
abbrev X87Extended := ExecFloat.Binary (exponentBits := 15) (fractionBits := 63)

/-- The two libraries' x87 formats correspond. -/
theorem hardwareFormat_x87Extended : hardwareFormat x87Extended = IEEEFloat.Format.x87 := rfl

/-- The 80-bit x87 encoding of a value. -/
def x87ToBits (x : X87Extended) : BitVec 80 :=
  toExplicit (fmt := x87Extended) (ofHardware (configuredToHardware x))

/-- The value that an x87 instruction reads from an 80-bit encoding, if it supports it. -/
def x87OfBits? (b : BitVec 80) : Option X87Extended :=
  (ofExplicit? (fmt := x87Extended) b).map fun x => configuredOfHardware (toHardware x)

/-- A value is recovered from its x87 encoding. -/
@[simp] theorem x87OfBits?_x87ToBits (x : X87Extended) : x87OfBits? (x87ToBits x) = some x := by
  unfold x87OfBits? x87ToBits
  rw [ofExplicit?_toExplicit]
  exact congrArg some (configuredOfHardware_configuredToHardware x)

/-- An x87 encoding is recovered from the value it is read as exactly when it is canonical. -/
theorem x87ToBits_x87OfBits?_iff (b : BitVec 80) :
    (x87OfBits? b).map x87ToBits = some b ↔
      XBits.isCanonical (f := IEEEFloat.Format.x87) b = true := by
  refine Iff.trans (iff_of_eq (congrArg (· = some b) ?_))
    (toExplicit_ofExplicit?_iff (fmt := x87Extended) b)
  unfold x87OfBits?
  cases ofExplicit? (fmt := x87Extended) b with
  | none => rfl
  | some x =>
    exact congrArg (fun w => some (toExplicit (fmt := x87Extended) (ofHardware w)))
      (configuredToHardware_configuredOfHardware (toHardware x))

/-- The x87 rules agree with FloatLib in every IEEE format with at least two fraction bits. -/
theorem x87_agrees (h : fmt.isIEEE = true) (hfrac : 2 ≤ fmt.fracWidth) {mode : IEEERoundingMode}
    {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? mode = some rm) :
    OperationsAgree .afterRounding false mode (.ofPolicy X86Float.x87Policy fmt rm) :=
  operationsAgree (conforms_x87Policy (wf_hardwareFormat hfrac)) h hfrac hm

/-- The x87 rules agree with FloatLib in the x87 format, on the words without the integer bit. -/
theorem x87Extended_agrees {mode : IEEERoundingMode} {rm : IEEEFloat.RoundingMode}
    (hm : hardwareMode? mode = some rm) :
    OperationsAgree .afterRounding false mode (.ofPolicy X86Float.x87Policy x87Extended rm) :=
  x87_agrees rfl (by decide) hm

/-- **The x87 operations agree on 80-bit encodings.** When every operand is one that x87 supports,
the result of an operation is the canonical encoding of a word, and that word and the flags agree
with FloatLib on the values read. -/
theorem x87_encodings_agree {mode : IEEERoundingMode} {rm : IEEEFloat.RoundingMode}
    (hm : hardwareMode? mode = some rm) (nan : IEEEFloat.Bits (hardwareFormat x87Extended))
    {call : Call (XBits (hardwareFormat x87Extended))} {read : Call (Model x87Extended)}
    (hread : call.traverse ofExplicit? = some read) :
    ∃ r, (Operations.ofPolicy X86Float.x87Policy x87Extended rm).runExplicit nan call =
        (XBits.ofCanon r.1, r.2) ∧
      CallAgrees .afterRounding false mode r read :=
  runExplicit_agrees (x87Extended_agrees hm) hread

end FloatLib.HardwareFloat
