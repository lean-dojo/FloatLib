/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.Posit.Model.Fields
public import FloatLib.Tactic.ReplacementProof
public import FloatLib.Util.Provenance

/-!
# Exact posit decoding

Decoding sorts every posit word into zero, NaR, or an ordinary value, and an ordinary value
becomes a number in the shared exact dyadic carrier. There are two decoders. Compiled code makes a
single pass over the word (`Model.decodeMagnitude`), while proofs use a transparent definition
that reads the fields one at a time (`Model.decodeFields`), and we prove the two equal.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.Posit

open FloatLib.Numerics

namespace Model

variable {format : Format}

/--
Decode a nonzero finite posit code into the shared dyadic execution carrier: the sign, the
significand and the scale of `decodeMagnitude` on the magnitude of the code.

It takes the sign and the encoded word as two arguments, so a caller that has already classified
the word can reuse the extraction. `decodeFiniteDyadic` below is the model-facing entry point.
-/
@[noinline] def decodeFiniteDyadicCode
    (format : Format) (negative : Bool) (code : Nat) :
    FloatLib.Numerics.Dyadic :=
  (decodeMagnitude format negative
    (if negative then format.modulus - code else code)).toDyadic

/--
Decode a nonzero finite posit into the shared dyadic execution carrier.

This decoder restores the magnitude, counts the regime and forms the trailing fields once.
`decodeFields` exposes the same quantities as independent projections for proofs, and the theorem
below proves the two agree.
-/
@[inline] def decodeFiniteDyadic
    (value : Model format) : FloatLib.Numerics.Dyadic :=
  decodeFiniteDyadicCode format value.signBit value.toNatBits

/-- The one-pass execution decoder agrees with the field decoder used in proofs. -/
theorem decodeFiniteDyadic_eq_decodeFields_toDyadic
    (value : Model format) :
    value.decodeFiniteDyadic = value.decodeFields.toDyadic := by
  rw [decodeFields_eq_decodeMagnitude]
  rfl

/-- Complete exact interpretation of a posit word. -/
inductive ExactValue (format : Format) where
  /-- The unique zero word. -/
  | zero
  /-- A nonzero finite dyadic rational together with its tapered fields. -/
  | finite (fields : DecodedFields format)
  /-- The unique Not-a-Real word. -/
  | nar
  deriving DecidableEq, Repr

/-- Decode every posit word, retaining its exact tapered fields. -/
@[inline] def decodeExact (value : Model format) : ExactValue format :=
  if value.isNaR then
    .nar
  else if value.isZero then
    .zero
  else
    .finite value.decodeFields

/--
One-pass compiled implementation of the optional exact-dyadic decoder.

Zero and NaR are handled before calling `decodeFiniteDyadic`, which decodes the nonzero finite
branch.
-/
@[inline] private def Internal.toDyadic?
    (value : Model format) : Option FloatLib.Numerics.Dyadic :=
  let code := value.toNatBits
  if code == format.signMaskNat then
    none
  else if code == 0 then
    some FloatLib.Numerics.Dyadic.zero
  else
    some (decodeFiniteDyadicCode format value.signBit code)

/-- Characterize the nonzero finite branch of exact posit decoding. -/
theorem decodeExact_eq_finite_iff
    (value : Model format) (fields : DecodedFields format) :
    value.decodeExact = .finite fields ↔
      value.isNaR = false ∧ value.isZero = false ∧
        value.decodeFields = fields := by
  by_cases hnar : value.isNaR = true
  · simp [decodeExact, hnar]
  · have hnarFalse := Bool.eq_false_of_not_eq_true hnar
    by_cases hzero : value.isZero = true
    · simp [decodeExact, hnarFalse, hzero]
    · have hzeroFalse := Bool.eq_false_of_not_eq_true hzero
      simp [decodeExact, hnarFalse, hzeroFalse]

/--
Decode the ordinary value into the shared exact dyadic carrier.

`none` means NaR and nothing else. The unique posit zero maps to the canonical dyadic zero, and all
other words keep their exact sign, integer significand, and binary scale.
-/
@[implemented_by Internal.toDyadic?, inline] def toDyadic?
    (value : Model format) : Option FloatLib.Numerics.Dyadic :=
  match value.decodeExact with
  | .zero => some FloatLib.Numerics.Dyadic.zero
  | .finite fields => some fields.toDyadic
  | .nar => none

/--
The one-pass compiled decoder is extensionally equal to the transparent logical decoder.

This proves equality of the Lean definitions used by `toDyadic?`'s `implemented_by` refinement,
and registers it, so that a compiled backend that decodes posits passes
`Provenance.requireCompiled`.
-/
@[replacement_proof]
private theorem Internal.toDyadic?_eq
    (value : Model format) :
    Internal.toDyadic? value = value.toDyadic? := by
  by_cases hnar : value = nar format
  · subst value
    simp [Internal.toDyadic?, Model.toDyadic?, decodeExact]
  · have hnarCode := mt (toNatBits_eq_signMaskNat_iff value).1 hnar
    by_cases hzero : value = zero format
    · subst value
      have hsignMask : (0 : Nat) ≠ format.signMaskNat := by
        simpa [Format.signMaskNat] using
          (Nat.ne_of_lt (Nat.two_pow_pos format.signIndex))
      simp [Internal.toDyadic?, Model.toDyadic?, decodeExact, hsignMask]
    · have hzeroCode := mt (toNatBits_eq_zero_iff value).1 hzero
      have hnarFalse : value.isNaR = false :=
        beq_eq_false_iff_ne.mpr hnar
      have hzeroFalse : value.isZero = false :=
        beq_eq_false_iff_ne.mpr hzero
      have hdecode :
          decodeFiniteDyadicCode format value.signBit value.toNatBits =
            value.decodeFields.toDyadic := by
        simpa only [decodeFiniteDyadic] using
          decodeFiniteDyadic_eq_decodeFields_toDyadic value
      simp [Internal.toDyadic?, Model.toDyadic?, decodeExact, hnarCode, hzeroCode,
        hnarFalse, hzeroFalse, hdecode]

/--
Posit Standard (2022), §§3–4: exact decoding directly from the stored code,
including the unique zero and NaR, at every standard width.

This exposes the one-pass decoder's proved equation without its private
implementation name.
-/
theorem toDyadic?_eq_code (value : Model format) :
    value.toDyadic? =
      let code := value.toNatBits
      if code == format.signMaskNat then none
      else if code == 0 then some FloatLib.Numerics.Dyadic.zero
      else some (decodeFiniteDyadicCode format value.signBit code) :=
  (Internal.toDyadic?_eq value).symm

/-- Exact decoding recognizes the unique posit zero word. -/
@[simp] theorem decodeExact_zero (format : Format) :
    decodeExact (zero format) = .zero := by
  simp [decodeExact]

/-- Exact decoding recognizes the unique posit NaR word. -/
@[simp] theorem decodeExact_nar (format : Format) :
    decodeExact (nar format) = .nar := by
  simp [decodeExact]

/-- The unique posit zero maps to the canonical shared dyadic zero. -/
@[simp] theorem toDyadic?_zero (format : Format) :
    toDyadic? (zero format) = some FloatLib.Numerics.Dyadic.zero := by
  simp [toDyadic?]

/-- NaR has no ordinary dyadic interpretation. -/
@[simp] theorem toDyadic?_nar (format : Format) :
    toDyadic? (nar format) = none := by
  simp [toDyadic?]

/-- An ordinary posit decodes to the dyadic value of its exact tapered fields. -/
theorem toDyadic?_eq_some_decodeFields
    (value : Model format)
    (hnar : value.isNaR = false)
    (hzero : value.isZero = false) :
    value.toDyadic? = some value.decodeFields.toDyadic := by
  unfold toDyadic?
  have hdecode :
      value.decodeExact = .finite value.decodeFields :=
    (decodeExact_eq_finite_iff value value.decodeFields).2
      ⟨hnar, hzero, rfl⟩
  rw [hdecode]

end Model
end FloatLib.Floats.Formats.Posit
