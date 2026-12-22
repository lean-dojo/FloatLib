/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import AArch64Float.Policy
public import IEEEFloat.Theory.BitFields
public import X86Float.Policy
public import X86Float.X87.Policy

import AArch64Float.Theory.Unpack
import X86Float.Theory.ClassTables

/-!
# Which architectures follow IEEE 754

lean-hardware-float describes an architecture by a `Policy`. `Conforms P f` lists what the
agreement theorems need of it in the format `f`. The policies of SSE and of the x87 unit conform in
every format, and so does the AArch64 policy when the environment neither flushes subnormal numbers
to zero nor traps underflow. Nothing is assumed about which NaN an operation returns.
-/

@[expose] public section

namespace FloatLib.HardwareFloat

open IEEEFloat (Bits)

/-- The policy keeps subnormal numbers in the format `f` and does not trap underflow. A NaN operand
gives a NaN, with the invalid flag exactly when an operand is signaling. -/
structure Conforms (P : IEEEFloat.Policy) (f : IEEEFloat.Format) : Prop where
  /-- Subnormal operands are kept. -/
  flushInput : P.flushInput f = none
  /-- Subnormal results are kept. -/
  flushOutput : P.flushOutput f = none
  /-- An exact tiny result raises no flag. -/
  exactTinyUnderflow : P.exactTinyUnderflow = false
  /-- Operands that are not NaNs select none, and the default NaN is a NaN. -/
  lawful : P.nan.Lawful
  /-- The NaN rule for one operand. -/
  nan1 : ∀ a : Bits f, a.isNaN = true →
    ∃ r, P.nan.nan1 a = some (r, { invalid := a.isSNaN }) ∧ r.isNaN = true
  /-- The NaN rule for two operands. -/
  nan2 : ∀ a b : Bits f, (a.isNaN || b.isNaN) = true →
    ∃ r, P.nan.nan2 a b = some (r, { invalid := a.isSNaN || b.isSNaN }) ∧ r.isNaN = true
  /-- The NaN rule for three operands. -/
  nan3 : ∀ a b c : Bits f, (a.isNaN || b.isNaN || c.isNaN) = true →
    ∃ r, P.nan.nan3 a b c = some (r, { invalid := a.isSNaN || b.isSNaN || c.isSNaN }) ∧
      r.isNaN = true

variable {f : IEEEFloat.Format}

/-- SSE returns the first NaN operand, quieted. -/
theorem propagate_of_isNaN (hf : f.WF) {ops : List (Bits f)} (h : ops.any Bits.isNaN = true) :
    ∃ r, X86Float.NaN.propagate ops = some (r, { invalid := ops.any Bits.isSNaN }) ∧
      r.isNaN = true := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome).mpr (List.any_eq_true.mp h))
  exact ⟨n.quiet, by simp only [X86Float.NaN.propagate, hn]; rfl,
    IEEEFloat.Bits.isNaN_quiet hf (List.find?_some hn)⟩

/-- SSE selects none of its operands when none is a NaN. -/
theorem propagate_eq_none {ops : List (Bits f)} (h : ∀ a ∈ ops, a.isNaN = false) :
    X86Float.NaN.propagate ops = none := by
  have hfind : ops.find? Bits.isNaN = none :=
    List.find?_eq_none.mpr fun a ha => by simp [h a ha]
  simp only [X86Float.NaN.propagate, hfind]

/-- The SSE policy conforms in every format. -/
theorem conforms_x86Policy (hf : f.WF) : Conforms X86Float.x86Policy f where
  flushInput := rfl
  flushOutput := rfl
  exactTinyUnderflow := rfl
  lawful :=
    { nan1_none := fun a ha => propagate_eq_none (by simp [ha])
      nan2_none := fun a b ha hb => propagate_eq_none (by simp [ha, hb])
      nan3_none := fun a b c ha hb hc => propagate_eq_none (by simp [ha, hb, hc])
      defaultNaN_isNaN := fun _ hf => X86Float.Bits.defaultNaN_isNaN hf }
  nan1 a h := by
    simpa [X86Float.x86Policy] using propagate_of_isNaN hf (ops := [a]) (by simpa using h)
  nan2 a b h := by
    simpa [X86Float.x86Policy] using propagate_of_isNaN hf (ops := [a, b]) (by simpa using h)
  nan3 a b c h := by
    simpa [X86Float.x86Policy, Bool.or_assoc] using
      propagate_of_isNaN hf (ops := [a, b, c]) (by simpa [or_assoc] using h)

/-- The x87 rule selects none of its operands when none is a NaN. -/
theorem x87_propagate_eq_none {ops : List (Bits f)} (h : ∀ a ∈ ops, a.isNaN = false) :
    X86Float.X87.propagate ops = none := by
  have hfilter : ops.filter Bits.isNaN = [] :=
    List.filter_eq_nil_iff.mpr fun a ha => by simp [h a ha]
  simp [X86Float.X87.propagate, hfilter]

/-- The x87 unit returns one of the NaN operands, quieted. -/
theorem x87_propagate_of_isNaN (hf : f.WF) {ops : List (Bits f)}
    (h : ops.any Bits.isNaN = true) :
    ∃ r, X86Float.X87.propagate ops = some (r, { invalid := ops.any Bits.isSNaN }) ∧
      r.isNaN = true := by
  have hwinner (l : List (Bits f)) (n : Bits f) (hn : n.isNaN = true)
      (hl : ∀ a ∈ l, a.isNaN = true) :
      (l.foldl (fun w c => if X86Float.X87.nanWins c w then c else w) n).isNaN = true := by
    induction l generalizing n with
    | nil => exact hn
    | cons a l ih =>
        refine ih _ ?_ fun b hb => hl b (List.mem_cons_of_mem _ hb)
        cases h : X86Float.X87.nanWins a n
        · simpa [h] using hn
        · simpa [h] using hl a List.mem_cons_self
  have hmem (a : Bits f) (ha : a ∈ ops.filter Bits.isNaN) : a.isNaN = true :=
    (List.mem_filter.mp ha).2
  unfold X86Float.X87.propagate
  cases hfilter : ops.filter Bits.isNaN with
  | nil =>
      obtain ⟨a, ha, hnan⟩ := List.any_eq_true.mp h
      have := List.mem_filter.mpr ⟨ha, hnan⟩
      rw [hfilter] at this
      exact absurd this List.not_mem_nil
  | cons n l =>
      rw [hfilter] at hmem
      exact ⟨_, rfl, IEEEFloat.Bits.isNaN_quiet hf (hwinner l n (hmem n List.mem_cons_self)
        fun a ha => hmem a (List.mem_cons_of_mem _ ha))⟩

/-- The x87 policy conforms in every format. -/
theorem conforms_x87Policy (hf : f.WF) : Conforms X86Float.x87Policy f where
  flushInput := rfl
  flushOutput := rfl
  exactTinyUnderflow := rfl
  lawful :=
    { nan1_none := fun a ha => x87_propagate_eq_none (by simp [ha])
      nan2_none := fun a b ha hb => x87_propagate_eq_none (by simp [ha, hb])
      nan3_none := fun a b c ha hb hc => x87_propagate_eq_none (by simp [ha, hb, hc])
      defaultNaN_isNaN := fun _ hf => X86Float.Bits.defaultNaN_isNaN hf }
  nan1 a h := by
    simpa [X86Float.x87Policy] using x87_propagate_of_isNaN hf (ops := [a]) (by simpa using h)
  nan2 a b h := by
    simpa [X86Float.x87Policy] using x87_propagate_of_isNaN hf (ops := [a, b]) (by simpa using h)
  nan3 a b c h := by
    simpa [X86Float.x87Policy, Bool.or_assoc] using
      x87_propagate_of_isNaN hf (ops := [a, b, c]) (by simpa [or_assoc] using h)

/-- AArch64 returns the first signaling NaN operand, else the first quiet one, quieted, or its
default NaN when `FPCR.DN` is set. -/
theorem selectNaN_of_isNaN (hf : f.WF) (dn : Bool) {ops : List (Bits f)}
    (h : ops.any Bits.isNaN = true) :
    ∃ r, AArch64Float.selectNaN dn ops = some (r, { invalid := ops.any Bits.isSNaN }) ∧
      r.isNaN = true := by
  have : f.IsWF := ⟨hf⟩
  unfold AArch64Float.selectNaN
  cases hs : ops.find? Bits.isSNaN with
  | some n =>
      have hsnan : n.isSNaN = true := List.find?_some hs
      have hany : ops.any Bits.isSNaN = true :=
        List.any_eq_true.mpr ⟨n, List.mem_of_find?_eq_some hs, hsnan⟩
      exact ⟨_, by rw [hany],
        AArch64Float.processNaN_isNaN dn (IEEEFloat.Bits.isNaN_of_isSNaN hsnan)⟩
  | none =>
      have hany : ops.any Bits.isSNaN = false := by
        simpa using List.find?_eq_none.mp hs
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp
        ((List.find?_isSome).mpr (List.any_eq_true.mp h))
      rw [hn, hany]
      exact ⟨_, rfl, AArch64Float.processNaN_isNaN dn (List.find?_some hn)⟩

/-- AArch64 selects none of its operands when none is a NaN. -/
theorem selectNaN_eq_none (dn : Bool) {ops : List (Bits f)} (h : ∀ a ∈ ops, a.isNaN = false) :
    AArch64Float.selectNaN dn ops = none := by
  have hsnan : ops.find? Bits.isSNaN = none := List.find?_eq_none.mpr fun a ha => by
    simp [IEEEFloat.Bits.isSNaN_of_not_isNaN (h a ha)]
  have hnan : ops.find? Bits.isNaN = none :=
    List.find?_eq_none.mpr fun a ha => by simp [h a ha]
  simp only [AArch64Float.selectNaN, hsnan, hnan]

/-- The AArch64 policy conforms without flushing to zero and without the underflow trap. -/
theorem conforms_aarch64Policy {env : AArch64Float.Env} (hfz : env.fz = false)
    (hfz16 : env.fz16 = false) (hufe : env.ufe = false) (hf : f.WF) :
    Conforms (AArch64Float.aarch64Policy env) f where
  flushInput := by
    simp [AArch64Float.aarch64Policy, AArch64Float.basePolicy, AArch64Float.flushInput, hfz, hfz16]
  flushOutput := by
    simp [AArch64Float.aarch64Policy, AArch64Float.basePolicy, AArch64Float.flushOutput, hfz, hfz16]
  exactTinyUnderflow := hufe
  lawful :=
    { nan1_none := fun a ha => selectNaN_eq_none env.dn (by simp [ha])
      nan2_none := fun a b ha hb => selectNaN_eq_none env.dn (by simp [ha, hb])
      nan3_none := fun a b c ha hb hc => selectNaN_eq_none env.dn (by simp [ha, hb, hc])
      defaultNaN_isNaN := fun _ hf => AArch64Float.defaultNaN_isNaN hf }
  nan1 a h := by simpa [AArch64Float.aarch64Policy, AArch64Float.basePolicy,
    AArch64Float.nanRules] using selectNaN_of_isNaN hf env.dn (ops := [a]) (by simpa using h)
  nan2 a b h := by simpa [AArch64Float.aarch64Policy, AArch64Float.basePolicy,
    AArch64Float.nanRules] using selectNaN_of_isNaN hf env.dn (ops := [a, b]) (by simpa using h)
  nan3 a b c h := by
    have hany : ([c, a, b] : List (Bits f)).any Bits.isNaN = true := by
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      revert h; cases a.isNaN <;> cases b.isNaN <;> cases c.isNaN <;> decide
    obtain ⟨r, hr, hn⟩ := selectNaN_of_isNaN hf env.dn hany
    refine ⟨r, hr.trans ?_, hn⟩
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_comm c.isSNaN]

end FloatLib.HardwareFloat
