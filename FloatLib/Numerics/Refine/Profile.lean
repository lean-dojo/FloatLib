/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Refine.Arithmetic

/-!
# Arithmetic profiles

A `Profile` is the arithmetic of a standard, an instruction set or a library: a `Contract` for
each operation it promises, the same in every format. Profiles are parameters, not a catalogue:

* `Profile.ieee754 rounding` gives every operation the correctly rounded result in the direction
  `rounding`, with the native overflow result and gradual underflow. In an IEEE format and an
  IEEE 754 direction this is IEEE 754-2019 arithmetic on finite operands with a defined exact
  result, the sign of a zero result included (§6.3); it allows any result for a zero divisor and
  for the square root of a negative number. Other directions and formats follow the same rule;
* `Profile.flushToZero rounding rule flushInputs` flushes tiny results by `rule` (FTZ) and, when
  `flushInputs`, reads subnormal operands as zeros (DAZ). The default `rule := .flushToZero`
  flushes the results whose gradual rounding is subnormal. x86 SSE and AVX with MXCSR.FZ, and PTX
  `.ftz`, flush the results that are tiny after rounding, `rule := .flushTinyAfterRounding`: just
  below the smallest normal value they return zero where the default rule asks for the smallest
  normal value (the band of `Numerics.Operation.Context`). A `Table` has no rounding under that
  rule. DAZ is a separate setting on x86, PTX `.ftz` flushes operands and results, and
  `rule := .gradual` flushes operands only;
* `Profile.relax P k` allows `k` more steps (`Contract.steps`) in every operation of `P`;
* `Profile.uniform c` gives every operation the contract `c`.

`Profile.spec S A P` is what `P` allows from operands in format `S` to results in format `A`, one
`Spec` over an operation and its operands, and the rest is the refinement core:

* `Profile.Refines S A P Q` is `Refines Eq Eq` between the two specs. `refines_of_check` proves it
  in every pair of formats from the computation `P.check Q`, and `not_refines_of_counterexample?`
  refutes it from one input of one operation.
* `Profile.Meets S A P run` says that the implementation `run` refines `P`'s spec.
  `Meets.of_refines` carries it along refinement, `meets_referenceRun` gives every profile an
  implementation, and `not_meets_of_violates` refutes it from one observed output.
-/

@[expose] public section

namespace FloatLib.Numerics.Refine

open Contract

/-- A contract for each operation, the same in every format; `none` where nothing is promised. -/
structure Profile where
  /-- The contract of each operation. -/
  contract : Op → Option Contract

namespace Profile

/-- Every operation with the contract `c`. -/
def uniform (c : Contract) : Profile :=
  ⟨fun _ => some c⟩

/-- Correct rounding in the direction `rounding`, with the native overflow result and gradual
underflow: IEEE 754-2019 arithmetic (§4.3 and §7.4, the operations of §5.4.1 and the conversion of
§5.4.2) in an IEEE format and direction, at finite operands with a defined exact result, with the
zero of the sign of §6.3 for a zero result. A zero divisor and the square root of a negative number
allow any result. -/
def ieee754 (rounding : RoundingMode := .nearest) : Profile :=
  uniform { policy := { rounding } }

/-- Flush-to-zero arithmetic: subnormal results flushed by `rule` (FTZ), and subnormal operands read
as zeros when `flushInputs` (DAZ). The default rule flushes a result whose gradual rounding is
subnormal; x86 (MXCSR.FZ) and PTX `.ftz` flush a result that is tiny after rounding, which is
`rule := .flushTinyAfterRounding`. -/
def flushToZero (rounding : RoundingMode := .nearest)
    (rule : UnderflowMode := .flushToZero) (flushInputs : Bool := true) : Profile :=
  uniform { policy := { rounding, underflow := rule }, flushInputs }

/-- `P` with `k` more steps (`Contract.steps`) allowed in every operation. -/
def relax (P : Profile) (k : ℕ) : Profile :=
  ⟨fun op => (P.contract op).map fun c => { c with steps := c.steps + k }⟩

variable (S A : Arithmetic)

/-- What `P` allows from operands in `S` to results in `A`, as one spec on an operation and its
operands: the results its contract allows, and every result where `P` promises nothing. -/
def spec (P : Profile) : Spec (Σ op : Op, Fin op.arity → S.Word) A.Word :=
  Spec.sigma fun op =>
    match P.contract op with
    | some c => Contract.Allows S A c op
    | none => fun _ _ => True

/-- Every result `P` allows, `Q` allows too. -/
def Refines (P Q : Profile) : Prop :=
  Refine.Refines Eq Eq (P.spec S A) (Q.spec S A)

/-- An implementation from operands in `S` to results in `A`. -/
abbrev Run : Type :=
  (op : Op) → (Fin op.arity → S.Word) → A.Word

/-- `run` returns only results that `P` allows: the function refines `P`'s spec. -/
def Meets (P : Profile) (run : Run S A) : Prop :=
  Refine.Refines Eq Eq (Spec.fn fun p => run p.1 p.2) (P.spec S A)

variable {S A}

/-! ## Proving refinement -/

/-- The verdict of `check` for one operation: `Q` promises nothing, or `P`'s contract passes
`Contract.check` against `Q`'s. -/
def checkOp (P Q : Profile) (op : Op) : Bool :=
  match Q.contract op, P.contract op with
  | none, _ => true
  | some cQ, some cP => cP.check cQ
  | some _, none => false

/-- The sufficient check of refinement, operation by operation. -/
def check (P Q : Profile) : Bool :=
  Op.all.all (checkOp P Q)

/-- `check` proves refinement in every pair of formats. -/
theorem refines_of_check {P Q : Profile} (h : P.check Q = true) (S A : Arithmetic) :
    P.Refines S A Q := by
  refine Refines.sigma fun op => ?_
  have hop := List.all_eq_true.mp h op (Op.mem_all op)
  unfold checkOp at hop
  split at hop
  next hQ => exact Refine.Refines.of_le fun _ _ _ => by simp [hQ]
  next cQ cP hQ hP =>
    simpa [hP, hQ, Contract.Refines] using Contract.refines_of_check (S := S) (A := A) hop op
  next => simp at hop

/-! ## Refuting refinement -/

/-- A result `P` allows for `op` at `x` that `Q` forbids, where `Q`'s contract rounds
deterministically and gives a reference result. Where `P` promises nothing or its reference result
is undefined, it allows every word, and the search tries the words near `Q`'s reference result
(`Arithmetic.candidates`) and the probes of `A`. Otherwise it tries the words near `P`'s reference
results at the entropies of `Contract.entropies`, which for stochastic rounding give each of its
outcomes. `none` when none of them is a counterexample. -/
def counterexample? (S A : Arithmetic) (P Q : Profile) (op : Op) (x : Fin op.arity → S.Word) :
    Option A.Word :=
  match Q.contract op with
  | none => none
  | some cQ =>
      match cQ.policy.rounding != .stochastic, reference S A cQ op x 0 with
      | true, some b =>
          let outside (r : A.Word) : Bool := !A.within? cQ.steps r b
          let anything := (A.candidates (cQ.steps + 1) b ++ A.probes).find? outside
          match P.contract op with
          | none => anything
          | some cP =>
              if (reference S A cP op x 0).isNone then anything
              else (entropies S A cP op x).findSome? fun e =>
                match reference S A cP op x e with
                | some a => (A.candidates cP.steps a).find? fun r =>
                    A.within? cP.steps r a && outside r
                | none => none
      | _, _ => none

/-- One input of one operation with a counterexample proves that `P` does not refine `Q`. -/
theorem not_refines_of_counterexample? {P Q : Profile} {op : Op} {x : Fin op.arity → S.Word}
    (hsome : (counterexample? S A P Q op x).isSome = true) : ¬ P.Refines S A Q := by
  obtain ⟨r, h⟩ := Option.isSome_iff_exists.mp hsome
  suffices hr : (P.spec S A) ⟨op, x⟩ r ∧
      ∃ cQ, Q.contract op = some cQ ∧ violates S A cQ op x r = true by
    obtain ⟨hP, cQ, hQ, hv⟩ := hr
    refine Refine.Refines.not_of_counterexample (a := ⟨op, x⟩) (b := r) rfl hP
      fun r' hr' heq => ?_
    subst heq
    exact not_allows_of_violates hv (by simpa [spec, Spec.sigma, hQ] using hr')
  unfold counterexample? at h
  split at h
  next => simp at h
  next cQ hQ =>
    split at h
    next b hdet hb =>
      -- A word outside the steps of `Q`'s reference result violates `cQ`.
      have hv {r : A.Word} (hr : (!A.within? cQ.steps r b) = true) :
          violates S A cQ op x r = true := by
        simpa [violates, hb] using And.intro (by simpa using hdet) hr
      cases hP : P.contract op with
      | none =>
          simp only [hP] at h
          have hr := List.find?_some h
          exact ⟨by simp [spec, Spec.sigma, hP], cQ, hQ, hv hr⟩
      | some cP =>
          simp only [hP] at h
          split at h
          next hnone =>
            have hallow : Contract.Allows S A cP op x r := Or.inl fun _ =>
              reference_eq_none_iff.mpr (Option.isNone_iff_eq_none.mp hnone)
            have hr := List.find?_some h
            exact ⟨by simpa [spec, Spec.sigma, hP] using hallow, cQ, hQ, hv hr⟩
          next =>
            obtain ⟨e, -, he⟩ := List.exists_of_findSome?_eq_some h
            split at he
            next a ha =>
              have hr := List.find?_some he
              simp only [Bool.and_eq_true] at hr
              have hallow : Contract.Allows S A cP op x r :=
                Or.inr ⟨e, a, ha, Arithmetic.within?_iff.mp hr.1⟩
              exact ⟨by simpa [spec, Spec.sigma, hP] using hallow, cQ, hQ, hv hr.2⟩
            next => simp at he
    next => simp at h

/-! ## Implementations -/

/-- An implementation of `P` is one of every profile `P` refines. -/
theorem Meets.of_refines {P Q : Profile} {run : Run S A} (hrun : P.Meets S A run)
    (h : P.Refines S A Q) : Q.Meets S A run :=
  (hrun.trans_of h fun _ _ _ h₁ h₂ => h₁.trans h₂).mono (fun a _ ha => ⟨a, rfl, ha⟩) fun _ _ h => h

/-- The reference implementation of `P`: each contract's rounding with entropy `0`, and
`A.zero false` (the positive zero, or the format's only zero) where it is undefined or `P`
promises nothing. -/
def referenceRun (S A : Arithmetic) (P : Profile) : Run S A := fun op x =>
  match P.contract op with
  | some c => (reference S A c op x 0).getD (A.zero false)
  | none => A.zero false

/-- Every profile has an implementation, its reference implementation. -/
theorem meets_referenceRun (S A : Arithmetic) (P : Profile) :
    P.Meets S A (referenceRun S A P) := by
  rintro ⟨op, x⟩ _ rfl _ rfl
  refine ⟨_, ?_, rfl⟩
  cases hc : P.contract op with
  | none => simp [spec, Spec.sigma, hc]
  | some c =>
      simp only [spec, Spec.sigma, referenceRun, hc]
      cases ha : reference S A c op x 0 with
      | none => exact Or.inl fun _ => reference_eq_none_iff.mpr ha
      | some a => exact Or.inr ⟨0, a, ha, by simpa using Arithmetic.Within.refl c.steps a⟩

/-- An observed output that violates `P`'s contract proves that the implementation does not meet
`P`. -/
theorem not_meets_of_violates {P : Profile} {run : Run S A} {op : Op} {c : Contract}
    (hc : P.contract op = some c) {x : Fin op.arity → S.Word}
    (h : violates S A c op x (run op x) = true) : ¬ P.Meets S A run :=
  Refine.Refines.not_of_counterexample (a := ⟨op, x⟩) rfl rfl fun r hr heq => by
    subst heq
    exact not_allows_of_violates h (by simpa [spec, Spec.sigma, hc] using hr)

end Profile

end FloatLib.Numerics.Refine
