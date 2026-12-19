/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Refine.Level

/-!
# Certificates: results that come with a witness a check accepts

Whoever produced a result (a compiler, a tuned kernel, a model that wrote the kernel) need not be
trusted when the result comes with a witness and a decidable check accepts the two. A
`Certificate ω spec` is such a check for witnesses of type `ω`, with the proof that it accepts only
results `spec` allows. The check is a `Bool`, so it runs compiled or in the kernel (`decide`), and
it is all one has to read.

`Certificate.refines`: the results a producer returns with an accepted witness refine the spec, to
the bits, whatever the producer is. `Certificate.refines_at` composes this with any refinement of
the spec, so a check against a spec of bits also gives its bound over the reals. A producer that
returns no accepted result has an empty set of results: the check says nothing about it, and
proves nothing wrong.
-/

@[expose] public section

namespace FloatLib.Numerics.Refine

@[inherit_doc] local infixr:80 " ∘r " => Relation.Comp

variable {α α' β β' ω : Type*}

/-- A check of certificates for `spec`: a decidable test of an input, a result and a witness, which
accepts only results the spec allows. The producer of the result and the witness is not trusted. -/
structure Certificate (ω : Type*) (spec : Spec α β) where
  /-- The test of an input, a claimed result and its witness. -/
  check : α → β → ω → Bool
  /-- A result accepted with some witness is one the spec allows. -/
  sound : ∀ a b w, check a b w = true → spec a b

namespace Certificate

variable {spec : Spec α β}

/-- What a producer delivers through the check: on each input, the results it returned with a
witness the check accepted. -/
def accepted (C : Certificate ω spec) (produce : Spec α (β × ω)) : Spec α β :=
  fun a b => ∃ w, produce a (b, w) ∧ C.check a b w = true

/-- **Accepted results refine the spec**, to the bits, whatever produced them. -/
theorem refines (C : Certificate ω spec) (produce : Spec α (β × ω)) :
    Refines Eq Level.bits (C.accepted produce) spec :=
  Refines.of_le fun a b ⟨w, _, h⟩ => C.sound a b w h

/-- Accepted results refine whatever the checked spec refines, under the same premises and at the
same level. -/
theorem refines_at (C : Certificate ω spec) (produce : Spec α (β × ω)) {under : α → α' → Prop}
    {level : β → β' → Prop} {spec' : Spec α' β'} (h : Refines under level spec spec') :
    Refines under level (C.accepted produce) spec' := by
  simpa using (C.refines produce).bits_trans h

end Certificate

end FloatLib.Numerics.Refine
