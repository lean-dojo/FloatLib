/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.Flocq.Theory.Rounding.Modes
public import FloatLib.Numerics.Core.Representation
public import FloatLib.Numerics.Quantization.Spec

/-!
# Flocq-style generic formats as ordinary FloatLib formats

Here a Flocq-style format, given by a radix and an exponent function, becomes an ordinary FloatLib
`EncodedFormat` that doesn't depend on any representation. A runtime code is a canonical pair of an
integer mantissa and an integer exponent. Lean erases the proof of canonicality, and the code
denotes the real number `m * β^e`. The central theorem, `representable_iff_genericRepresentable`,
says
that a real is representable in the common system if and only if it satisfies
`GenericRepresentable`.

The definitions mirror the separation in Flocq between:

- `generic_format`, which characterizes representable real values,
- `Valid_exp`, which constrains exponent-selection functions,
- a rounding operator proved to return a generic-format value.

Primary references:

- S. Boldo and G. Melquiond, “Flocq: A Unified Library for Proving Floating-Point Algorithms in
  Coq,” ARITH 2011, pp. 243–252, §III-D, DOI 10.1109/ARITH.2011.40.
- Flocq 4.2.2 release, `src/Core/Generic_fmt.v`, definitions `generic_format` and `Valid_exp`:
  <https://flocq.gitlabpages.inria.fr/releases/flocq-4.2.2.tar.gz>.
- Flocq project documentation: <https://flocq.gitlabpages.inria.fr/flocq/>.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.Flocq

open FloatLib.Numerics
open FloatLib.Floats.Formats.BinaryInterchange.Model (IEEERoundingMode)

/--
Type-level identity of the generic radix/exponent-function format.

The constructor carries no format data. The radix and exponent function are type parameters, so
specialized users do not pass a runtime descriptor through arithmetic kernels.
-/
inductive GenericFormat (β : Numerics.Radix) (fexp : ℤ → ℤ) where
  /-- The only value: the radix and the exponent function are in the type. -/
  | format

/-- Canonical mantissa/exponent codes of a valid Flocq-style generic format. -/
abbrev CanonicalCode (β : Numerics.Radix) (fexp : ℤ → ℤ) [ValidExp fexp] :=
  { value : FloatRep β // Canonical β fexp value }

instance (β : Numerics.Radix) (fexp : ℤ → ℤ) [ValidExp fexp] :
    EncodedFormat (GenericFormat β fexp) where
  Code := CanonicalCode β fexp
  Scalar := ℝ

noncomputable instance (β : Numerics.Radix) (fexp : ℤ → ℤ) [ValidExp fexp] :
    FormatSemantics (GenericFormat β fexp) where
  denote code := .finite (toReal code.val)

variable (β : Numerics.Radix) (fexp : ℤ → ℤ) [ValidExp fexp]

/-- A canonical code represents `x` if and only if `x` is the real built from its mantissa and
exponent. -/
@[simp] theorem represents_iff (code : FormatCode (GenericFormat β fexp)) (x : ℝ) :
    FormatRepresents (GenericFormat β fexp) code x ↔ toReal code.val = x := by
  change
    NumericalValue.finite (toReal code.val) = NumericalValue.finite x ↔
      toReal code.val = x
  simp

/--
Common FloatLib representability coincides with the Flocq-style `generic_format`
predicate.
-/
theorem representable_iff_genericRepresentable (x : ℝ) :
    (formatSystem (GenericFormat β fexp)).Representable x ↔
      GenericRepresentable β fexp x := by
  constructor
  · rintro ⟨code, hcode⟩
    have hvalue : toReal code.val = x :=
      (represents_iff β fexp code x).1 hcode
    rw [← hvalue]
    exact genericRepresentable_of_canonical code.val code.property
  · intro hx
    obtain ⟨value, hvalue, hcanonical⟩ :=
      canonical_exists_of_generic (β := β) (fexp := fexp) hx
    exact ⟨⟨value, hcanonical⟩, (represents_iff β fexp _ x).2 hvalue.symm⟩

/--
Choose a canonical code for a value already known to belong to the generic format.

It is noncomputable and meant for proofs. Concrete fixed-precision format families supply their
own executable packing kernels.
-/
noncomputable def encodeGeneric (x : ℝ) (hx : GenericRepresentable β fexp x) :
    FormatCode (GenericFormat β fexp) :=
  let witness := canonical_exists_of_generic (β := β) (fexp := fexp) hx
  ⟨Classical.choose witness, (Classical.choose_spec witness).2⟩

/-- `encodeGeneric` denotes the real value from which it was chosen. -/
theorem encodeGeneric_represents (x : ℝ) (hx : GenericRepresentable β fexp x) :
    FormatRepresents (GenericFormat β fexp) (encodeGeneric β fexp x hx) x := by
  apply (represents_iff β fexp _ x).2
  exact (Classical.choose_spec
    (canonical_exists_of_generic (β := β) (fexp := fexp) hx)).1.symm

/-- Round a real input and choose a canonical code for the rounded generic-format value. -/
noncomputable def roundCode (mode : IEEERoundingMode) (x : ℝ) :
    FormatCode (GenericFormat β fexp) :=
  encodeGeneric β fexp
    (round (β := β) (fexp := fexp) (roundingFunction mode) x)
    (genericRepresentable_round (roundingFunction mode) x)

/-- The selected code denotes the rounded result in the given direction. -/
theorem roundCode_represents (mode : IEEERoundingMode) (x : ℝ) :
    FormatRepresents (GenericFormat β fexp) (roundCode β fexp mode x)
      (round (β := β) (fexp := fexp) (roundingFunction mode) x) := by
  exact encodeGeneric_represents β fexp _ _

/-- Relational quantization contract for the six rounding directions of `IEEERoundingMode`. -/
noncomputable def roundingSpec :
    Numerics.Quantization.Spec IEEERoundingMode ℝ
      (FormatCode (GenericFormat β fexp)) :=
  Numerics.Quantization.Spec.represents
    (formatSystem (GenericFormat β fexp))
    fun mode x => round (β := β) (fexp := fexp) (roundingFunction mode) x

/-- `roundCode` implements the common relational quantization contract. -/
theorem roundCode_refines :
    (roundingSpec β fexp).Implements (roundCode β fexp) := by
  intro mode x
  exact roundCode_represents β fexp mode x

/-- Rounding an already representable real in any of the six directions denotes that same real. -/
theorem roundCode_of_representable (mode : IEEERoundingMode) {x : ℝ}
    (hx : (formatSystem (GenericFormat β fexp)).Representable x) :
    FormatRepresents (GenericFormat β fexp)
      (roundCode β fexp mode x) x := by
  rw [representable_iff_genericRepresentable β fexp x] at hx
  simpa [round_preserves_generic (roundingFunction mode) x hx] using
    roundCode_represents β fexp mode x

end FloatLib.Floats.Formats.Flocq
