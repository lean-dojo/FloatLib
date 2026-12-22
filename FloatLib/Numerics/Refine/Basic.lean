/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import Mathlib.Logic.Relation

/-!
# Refinement: one spec, many implementations

A spec is a relation: on each input, the results it allows (`Spec`). An implementation is described
the same way, by the results its runs can return, so one whose schedule or reduction order is not
fixed is a relation too, and a function is the special case `Spec.fn`.

`Refines under level impl spec` says that `impl` refines `spec`: whenever `under` relates an input
of the implementation to an input of the spec, every result the implementation can return is
matched by `level` with a result the spec allows. `under` holds the premises and `level` says how
results are compared (`Refine.Level`: the same bits, the same value once read, or within `ε`).

The laws, each proved once for all relations:

* `Refines.refl`, `Refines.of_le`: a spec refines itself, and so does anything that returns only
  results it allows.
* `Refines.trans`, vertical composition: a refinement of `mid` and a refinement by `mid` compose,
  premises with premises and levels with levels (`Relation.Comp`).
* `Refines.trans_of`: the same, through any level the two levels compose into.
* `Refines.mono`: stronger premises and a coarser level.
* `Refines.seq`, `Refines.prod` and `Refines.sigma`, horizontal composition: one after the other,
  side by side, and a family (such as a set of operations) taken as one spec.
* `Refines.not_of_counterexample`: one input and one result the spec does not match refute a
  refinement.
* `Refines.to_fn_iff`, `Refines.fn_iff`, `Refines.given_fn_iff`: what the claim says of functions.

This folder imports Lean and Mathlib only, so every FloatLib format and every library built on
FloatLib can state its refinements with it.
-/

@[expose] public section

namespace FloatLib.Numerics.Refine

universe u v

@[inherit_doc] local infixr:80 " ∘r " => Relation.Comp

variable {α α' α'' β β' β'' γ γ' δ δ' : Type*}

/-- A specification: the results it allows on each input. An implementation is described the same
way, by the results its runs can return: one whose schedule or reduction order is not fixed can
return several, and a function is the special case `Spec.fn`. -/
abbrev Spec (α : Type u) (β : Type v) : Type (max u v) := α → β → Prop

namespace Spec

/-- The spec of a function: on `a` it allows `f a` and nothing else. -/
def fn (f : α → β) : Spec α β := fun a b => f a = b

/-- Two specs side by side: on a pair of inputs, the pairs of one result of each. -/
def prod (S : Spec α β) (T : Spec γ δ) : Spec (α × γ) (β × δ) := fun a b => S a.1 b.1 ∧ T a.2 b.2

/-- A family of specs as one spec: on `⟨i, a⟩` the results that spec `i` allows on `a`, as for a
set of operations, each with its own operands. -/
def sigma {ι : Type*} {α : ι → Type*} (S : ∀ i, Spec (α i) β) : Spec (Σ i, α i) β :=
  fun a b => S a.1 a.2 b

end Spec

/-- The premise `C` on an input that the implementation and the spec take as it is. -/
def Given (C : α → Prop) : α → α → Prop := fun a a' => C a ∧ a = a'

/-- **Refinement.** `impl` refines `spec` at `level` under `under`: whenever `under` relates an
input of the implementation to an input of the spec, every result the implementation can return is
matched by `level` with a result the spec allows. `under` holds the premises: which inputs the
claim covers, and how an implementation's input reads as the spec's (`Eq` or `Given C` when both
take the same input). `level` says how results are compared: one of `Level.bits`, `Level.reals`
and `Level.within`, or a representation such as "these buffers stand for that tensor".

A refinement promises no run: an implementation that returns nothing on an input refines every
spec there. A claim that an implementation refines a spec is meant together with a proof that it
returns results, such as `Profile.meets_referenceRun` for the arithmetic profiles. -/
def Refines (under : α → α' → Prop) (level : β → β' → Prop) (impl : Spec α β) (spec : Spec α' β') :
    Prop :=
  ∀ ⦃a a'⦄, under a a' → ∀ ⦃b⦄, impl a b → ∃ b', spec a' b' ∧ level b b'

namespace Refines

variable {under : α → α' → Prop} {level : β → β' → Prop} {impl : Spec α β} {spec : Spec α' β'}

/-- An implementation that returns only results the spec allows refines it, to the bits. -/
theorem of_le {impl spec : Spec α β} (h : ∀ a b, impl a b → spec a b) : Refines Eq Eq impl spec :=
  fun a _ ha b hb => ⟨b, ha ▸ h a b hb, rfl⟩

/-- A spec refines itself, to the bits. -/
theorem refl (spec : Spec α β) : Refines Eq Eq spec spec := of_le fun _ _ h => h

/-- **Vertical composition.** If `impl` refines `mid` and `mid` refines `spec`, then `impl` refines
`spec`: under the two premises one after the other, at the two levels one after the other. -/
theorem trans {under' : α' → α'' → Prop} {level' : β' → β'' → Prop} {mid : Spec α' β'}
    {spec : Spec α'' β''} (h : Refines under level impl mid) (h' : Refines under' level' mid spec) :
    Refines (under ∘r under') (level ∘r level') impl spec := by
  rintro a a'' ⟨a', ha, ha'⟩ b hb
  obtain ⟨b', hmid, hb'⟩ := h ha hb
  obtain ⟨b'', hspec, hb''⟩ := h' ha' hmid
  exact ⟨b'', hspec, b', hb', hb''⟩

/-- **Composition through a level.** Vertical composition, when results related at `level₁` and
then at `level₂` are related at `level`. Some levels compose only under such a premise. A distance
in steps of a successor function adds up when the function is injective, and may not add up where
it is not: in a `Table` two words of one nonzero value below another value step to the same word,
so each is one step from it but no number of steps from the other. -/
theorem trans_of {under' : α' → α'' → Prop} {level₁ : β → β' → Prop} {level₂ : β' → β'' → Prop}
    {level : β → β'' → Prop} {mid : Spec α' β'} {spec : Spec α'' β''}
    (h : Refines under level₁ impl mid) (h' : Refines under' level₂ mid spec)
    (hlevel : ∀ b b' b'', level₁ b b' → level₂ b' b'' → level b b'') :
    Refines (under ∘r under') level impl spec := by
  rintro a a'' ha b hb
  obtain ⟨b'', hspec, b', h₁, h₂⟩ := h.trans h' ha hb
  exact ⟨b'', hspec, hlevel b b' b'' h₁ h₂⟩

/-- A refinement holds under stronger premises and at a coarser level. -/
theorem mono {under' : α → α' → Prop} {level' : β → β' → Prop} (h : Refines under level impl spec)
    (hunder : ∀ a a', under' a a' → under a a') (hlevel : ∀ b b', level b b' → level' b b') :
    Refines under' level' impl spec :=
  fun a a' ha b hb =>
    let ⟨b', hspec, hb'⟩ := h (hunder a a' ha) hb
    ⟨b', hspec, hlevel b b' hb'⟩

/-- **Sequencing.** If the first step's results are related as the second step's premises ask, the
two implementations one after the other refine the two specs one after the other. -/
theorem seq {mid : β → β' → Prop} {level : γ → γ' → Prop} {impl' : Spec β γ} {spec' : Spec β' γ'}
    (h : Refines under mid impl spec) (h' : Refines mid level impl' spec') :
    Refines under level (impl ∘r impl') (spec ∘r spec') := by
  rintro a a' ha c ⟨b, hb, hc⟩
  obtain ⟨b', hspec, hb'⟩ := h ha hb
  obtain ⟨c', hspec', hc'⟩ := h' hb' hc
  exact ⟨c', ⟨b', hspec, hspec'⟩, hc'⟩

/-- **Products.** Two refinements side by side: the pair of implementations refines the pair of
specs, under both premises and at both levels. -/
theorem prod {under' : γ → γ' → Prop} {level' : δ → δ' → Prop} {impl' : Spec γ δ}
    {spec' : Spec γ' δ'} (h : Refines under level impl spec)
    (h' : Refines under' level' impl' spec') :
    Refines (Spec.prod under under') (Spec.prod level level') (impl.prod impl')
      (spec.prod spec') := by
  rintro a a' ⟨ha, ha'⟩ b ⟨hb, hb'⟩
  obtain ⟨c, hspec, hc⟩ := h ha hb
  obtain ⟨c', hspec', hc'⟩ := h' ha' hb'
  exact ⟨(c, c'), ⟨hspec, hspec'⟩, hc, hc'⟩

/-- **Families.** Refinements of each member of a family, at one level, refine the family as one
spec. -/
theorem sigma {ι : Type*} {α : ι → Type*} {impl : ∀ i, Spec (α i) β} {spec : ∀ i, Spec (α i) β'}
    (h : ∀ i, Refines Eq level (impl i) (spec i)) :
    Refines Eq level (Spec.sigma impl) (Spec.sigma spec) := by
  rintro a _ rfl b hb
  exact h a.1 rfl hb

/-- **Counterexamples.** Inputs the premises relate and a result of the implementation that no
result the spec allows matches at `level` refute the refinement. -/
theorem not_of_counterexample {a : α} {a' : α'} {b : β} (hunder : under a a') (himpl : impl a b)
    (hnone : ∀ b', spec a' b' → ¬ level b b') : ¬ Refines under level impl spec :=
  fun h => let ⟨b', hspec, hb'⟩ := h hunder himpl; hnone b' hspec hb'

/-- An implementation refines a function exactly when each of its results is matched with the
function's value. -/
theorem to_fn_iff {g : α' → β'} :
    Refines under level impl (Spec.fn g) ↔ ∀ a a', under a a' → ∀ b, impl a b → level b (g a') :=
  ⟨fun h _ _ ha _ hb => let ⟨_, hg, hb'⟩ := h ha hb; hg ▸ hb',
    fun h a a' ha b hb => ⟨g a', rfl, h a a' ha b hb⟩⟩

/-- A function refines a function exactly when related inputs give matched values. -/
theorem fn_iff {f : α → β} {g : α' → β'} :
    Refines under level (Spec.fn f) (Spec.fn g) ↔ ∀ a a', under a a' → level (f a) (g a') :=
  to_fn_iff.trans ⟨fun h a a' ha => h a a' ha (f a) rfl, fun h a a' ha _ hb => hb ▸ h a a' ha⟩

/-- Under a premise on a shared input, a function refines a function exactly when their values are
matched on every input that meets the premise. -/
theorem given_fn_iff {C : α → Prop} {f : α → β} {g : α → β'} :
    Refines (Given C) level (Spec.fn f) (Spec.fn g) ↔ ∀ a, C a → level (f a) (g a) :=
  fn_iff.trans ⟨fun h a ha => h a a ⟨ha, rfl⟩, fun h a _ ha => ha.2 ▸ h a ha.1⟩

end Refines

end FloatLib.Numerics.Refine
