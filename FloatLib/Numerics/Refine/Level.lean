/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Refine.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# The three levels of a refinement

The level of a refinement says how a result of the implementation is compared with a result the
spec allows. Any relation can be a level. Three are standard:

* `Level.bits`: the same bits. The result is one the spec allows.
* `Level.reals read`: the same value once the result is read by `read`. Over the reals, `read` is
  the decoding of a float format, the real value of each word.
* `Level.within read ε`: within `ε` of an allowed value once read, in a pseudometric space.

They compose as one expects, and each law below is one line from `Refines.trans`, `Refines.seq` or
`Refines.prod`:

* Bits then any level is that level, and any level then bits (`Refines.bits_trans`,
  `Refines.trans_bits`).
* Reading twice is reading by the composition (`Level.reals_comp`, `Level.reals_comp_within`).
* Within `ε₁` then within `ε₂` is within `ε₁ + ε₂`, by the triangle inequality
  (`Level.within_comp`, `Refines.within_trans`).
* A refinement to the bits gives one over the reals through any reading: the implementation, read,
  returns what the spec allows, read (`Refines.reals_of_bits`).
* The same value is within every `ε ≥ 0`, and within `ε` is within every larger `ε'`
  (`Level.within_of_reals`, `Level.within_mono`).
* A pair is compared at a level when both parts are (`Level.bits_prod`, `Level.reals_prod`,
  `Level.within_prod`, with the larger of the two distances on a pair).
-/

@[expose] public section

namespace FloatLib.Numerics.Refine

@[inherit_doc] local infixr:80 " ∘r " => Relation.Comp

variable {α α' α'' β β' γ V V' W : Type*}

namespace Level

/-- **The same bits**: the result is one the spec allows. -/
abbrev bits : β → β → Prop := Eq

/-- **The same value** once the result is read by `read`: over the reals, when `read` is the
decoding of a float format, the real value of each word. As a relation it is the spec of the
function `read`, so it is defined as `Spec.fn read`. -/
def reals (read : β → V) : β → V → Prop := Spec.fn read

/-- **Within `ε`** of an allowed value once the result is read by `read`. -/
def within [PseudoMetricSpace V] (read : β → V) (ε : ℝ) : β → V → Prop :=
  fun b v => dist (read b) v ≤ ε

/-- Reading by `read` and then by `read'` is reading by their composition. -/
theorem reals_comp (read : β → V) (read' : V → W) :
    reals read ∘r reals read' = reals (read' ∘ read) := by
  funext b w
  simp [Relation.Comp, reals, Spec.fn]

/-- Reading by `read`, then being within `ε` once read by `read'`, is being within `ε` once read
by their composition. -/
theorem reals_comp_within [PseudoMetricSpace W] (read : β → V) (read' : V → W) (ε : ℝ) :
    reals read ∘r within read' ε = within (read' ∘ read) ε := by
  funext b w
  simp [Relation.Comp, reals, Spec.fn, within]

/-- **Within `ε₁`, then within `ε₂`, is within `ε₁ + ε₂`**: the triangle inequality. -/
theorem within_comp [PseudoMetricSpace V] (read : β → V) (ε₁ ε₂ : ℝ) (b : β) (v : V)
    (h : (within read ε₁ ∘r within id ε₂) b v) : within read (ε₁ + ε₂) b v :=
  let ⟨u, hu, hv⟩ := h
  (dist_triangle (read b) u v).trans (add_le_add hu hv)

/-- Within `ε` is within every larger `ε'`. -/
theorem within_mono [PseudoMetricSpace V] {read : β → V} {ε ε' : ℝ} (hε : ε ≤ ε') (b : β) (v : V)
    (h : within read ε b v) : within read ε' b v :=
  le_trans h hε

/-- The same value is within every `ε ≥ 0`. -/
theorem within_of_reals [PseudoMetricSpace V] {read : β → V} {ε : ℝ} (hε : 0 ≤ ε) (b : β) (v : V)
    (h : reals read b v) : within read ε b v := by
  have h' : read b = v := h
  simp [within, h', hε]

/-- Two pairs have the same bits when both parts do. -/
theorem bits_prod : Spec.prod (bits : β → β → Prop) (bits : γ → γ → Prop) = bits := by
  funext a b
  simp [Spec.prod, Prod.ext_iff]

/-- A pair read part by part has the same value when both parts do. -/
theorem reals_prod (read : β → V) (read' : γ → W) :
    Spec.prod (reals read) (reals read') = reals (Prod.map read read') := by
  funext a b
  simp [Spec.prod, reals, Spec.fn, Prod.ext_iff]

/-- A pair read part by part is within `ε` when both parts are, with the larger of the two
distances as the distance of pairs. -/
theorem within_prod [PseudoMetricSpace V] [PseudoMetricSpace W] (read : β → V) (read' : γ → W)
    (ε : ℝ) : Spec.prod (within read ε) (within read' ε) = within (Prod.map read read') ε := by
  funext a b
  simp [Spec.prod, within, Prod.dist_eq]

end Level

namespace Refines

variable {under : α → α' → Prop} {under' : α' → α'' → Prop}

/-- A refinement to the bits, then one at any level, is one at that level. -/
theorem bits_trans {level : β → β' → Prop} {impl : Spec α β} {mid : Spec α' β}
    {spec : Spec α'' β'} (h : Refines under Level.bits impl mid)
    (h' : Refines under' level mid spec) : Refines (under ∘r under') level impl spec := by
  simpa using h.trans h'

/-- A refinement at any level, then one to the bits, is one at that level. -/
theorem trans_bits {level : β → β' → Prop} {impl : Spec α β} {mid : Spec α' β'}
    {spec : Spec α'' β'} (h : Refines under level impl mid)
    (h' : Refines under' Level.bits mid spec) : Refines (under ∘r under') level impl spec := by
  simpa using h.trans h'

/-- **Within `ε₁`, then within `ε₂`, refines within `ε₁ + ε₂`.** -/
theorem within_trans [PseudoMetricSpace V] {read : β → V} {ε₁ ε₂ : ℝ} {impl : Spec α β}
    {mid : Spec α' V} {spec : Spec α'' V} (h : Refines under (Level.within read ε₁) impl mid)
    (h' : Refines under' (Level.within id ε₂) mid spec) :
    Refines (under ∘r under') (Level.within read (ε₁ + ε₂)) impl spec :=
  (h.trans h').mono (fun _ _ ha => ha) (Level.within_comp read ε₁ ε₂)

/-- **A refinement to the bits gives one over the reals**, through any reading `read`: the results
of the implementation read as the readings of results the spec allows. -/
theorem reals_of_bits {impl : Spec α β} {spec : Spec α' β} (read : β → V)
    (h : Refines under Level.bits impl spec) :
    Refines under (Level.reals read) impl (spec ∘r Spec.fn read) :=
  fun _ _ ha b hb =>
    let ⟨b', hspec, hb'⟩ := h ha hb
    ⟨read b, ⟨b', hspec, congrArg read hb'.symm⟩, rfl⟩

end Refines

end FloatLib.Numerics.Refine
