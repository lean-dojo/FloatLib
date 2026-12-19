/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Refine.Profile
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Searching for refuting inputs, and reports

Two contracts differ where their rounding rules differ. Each format lists such operands as its
`probes`, and `Profile.refutation? S A P Q` returns an operation and the position of the first
tuple of probes with a `Profile.counterexample?`; `Profile.not_refines_of_counterexample?` turns it
into a proof, which the kernel checks by evaluation. The search is a heuristic over a fixed list, so
`none` proves nothing.

`Profile.compare S A P Q` writes the comparison of two profiles, operation by operation: the
verdict, the contract fields that differ, and the counterexample.

`Profile.meets_of_meets?` proves that an implementation meets a profile at every input of a format
whose words are all listed, such as every `Table`, from the computation `Profile.meets?`.
-/

@[expose] public section

namespace FloatLib.Numerics.Refine

open Contract

/-- Every function `Fin n → α` with values in `xs`. -/
def tuples {α : Type} (xs : List α) : (n : ℕ) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | n + 1 => xs.flatMap fun a => (tuples xs n).map (Fin.cons a)

/-- The `i`-th tuple of probes of `S` for `op`, as a proof names a witness. -/
def probeTuple (S : Arithmetic) (op : Op) (i : ℕ) : Fin op.arity → S.Word :=
  (tuples S.probes op.arity).getD i fun _ => S.zero false

/-- The position of the first probe tuple of `op` with a counterexample. -/
def Profile.refutingProbe? (S A : Arithmetic) (P Q : Profile) (op : Op) : Option ℕ :=
  (tuples S.probes op.arity).findIdx? fun x => (Profile.counterexample? S A P Q op x).isSome

/-- The first refutation of `P` against `Q`: an operation and the position of a probe tuple with a
counterexample. -/
def Profile.refutation? (S A : Arithmetic) (P Q : Profile) : Option (Op × ℕ) :=
  Op.all.findSome? fun op => (Profile.refutingProbe? S A P Q op).map (op, ·)

/-- The constructor name in `repr`, without its namespace. -/
def shortRepr {α : Type} [Repr α] (a : α) : String :=
  ((reprStr a).splitOn ".").getLast?.getD ""

/-- The fields in which two contracts differ, each as `name: first vs second`. -/
def Contract.differences (c₁ c₂ : Contract) : List String :=
  let field (name : String) (a b : String) := if a == b then [] else [s!"{name}: {a} vs {b}"]
  let operands (c : Contract) := if c.flushInputs then "read as zero" else "kept"
  field "rounding" (shortRepr c₁.policy.rounding) (shortRepr c₂.policy.rounding) ++
  field "overflow" (shortRepr c₁.policy.overflow) (shortRepr c₂.policy.overflow) ++
  field "underflow" (shortRepr c₁.policy.underflow) (shortRepr c₂.policy.underflow) ++
  field "subnormal operands" (operands c₁) (operands c₂) ++
  field "steps" (toString c₁.steps) (toString c₂.steps)

/-- The operands of the `i`-th probe tuple, as text. -/
def operandsText (S : Arithmetic) (op : Op) (i : ℕ) : String :=
  let x := probeTuple S op i
  "(" ++ ", ".intercalate ((List.finRange op.arity).map fun j => S.text (x j)) ++ ")"

/-- The reference result of `c` at the `i`-th probe tuple, as text. -/
def resultText (S A : Arithmetic) (c : Contract) (op : Op) (i : ℕ) : String :=
  match reference S A c op (probeTuple S op i) 0 with
  | some r => A.text r
  | none => "anything"

/-- The counterexample at the `i`-th probe tuple, as text. -/
def counterexampleText (S A : Arithmetic) (P Q : Profile) (op : Op) (cQ : Contract) (i : ℕ) :
    String :=
  match Profile.counterexample? S A P Q op (probeTuple S op i) with
  | some r =>
      let within := if cQ.steps == 0 then "only " else s!"only results within {cQ.steps} steps of "
      s!"at {operandsText S op i} the first allows {A.text r}; the second allows {within}" ++
        resultText S A cQ op i
  | none => s!"at {operandsText S op i}"

/-- The comparison of `P` with `Q` at `op`: the verdict, then one indented line for each contract
field that differs and for the counterexample. -/
def Profile.compareOp (S A : Arithmetic) (P Q : Profile) (op : Op) : String :=
  let lines (verdict : String) (rest : List String) :=
    "\n".intercalate ((op.name ++ ": " ++ verdict) :: rest.map ("  " ++ ·))
  let refuting := Profile.refutingProbe? S A P Q op
  match Q.contract op, P.contract op with
  | none, _ => lines "the second promises nothing" []
  | some cQ, none =>
      lines "missing in the first" (refuting.toList.map (counterexampleText S A P Q op cQ))
  | some cQ, some cP =>
      let diff := cP.differences cQ
      if cP.check cQ then lines "refines" diff
      else match refuting with
        | some i => lines "does not refine" (diff ++ [counterexampleText S A P Q op cQ i])
        | none => lines "not settled by the check or the probes" diff

/-- The comparison of `P` with `Q`, operation by operation. -/
def Profile.compare (S A : Arithmetic) (P Q : Profile) : String :=
  "\n".intercalate (Op.all.map (Profile.compareOp S A P Q))

/-! ## Every input of a small format -/

/-- Every function `Fin n → α` with values in `xs` is in `tuples xs n`. -/
theorem mem_tuples {α : Type} {xs : List α} {n : ℕ} {x : Fin n → α} (h : ∀ i, x i ∈ xs) :
    x ∈ tuples xs n := by
  induction n with
  | zero => simp [tuples, Subsingleton.elim x Fin.elim0]
  | succ n ih =>
      simp only [tuples, List.mem_flatMap, List.mem_map]
      exact ⟨x 0, h 0, Fin.tail x, ih fun i => h i.succ, Fin.cons_self_tail x⟩

/-- `run` gives at every tuple of `words` a result `P` allows: the check of `Contract.allows?` at
every input, for a format whose words are all in `words`. -/
def Profile.meets? (S A : Arithmetic) (P : Profile) (run : Profile.Run S A) (words : List S.Word) :
    Bool :=
  Op.all.all fun op =>
    match P.contract op with
    | some c => (tuples words op.arity).all fun x => allows? S A c op x (run op x)
    | none => true

/-- `meets?` over a list of all the words proves that `run` meets `P`. -/
theorem Profile.meets_of_meets? {S A : Arithmetic} {P : Profile} {run : Profile.Run S A}
    {words : List S.Word} (hwords : ∀ w, w ∈ words) (h : Profile.meets? S A P run words = true) :
    P.Meets S A run := by
  rintro ⟨op, x⟩ _ rfl _ rfl
  refine ⟨_, ?_, rfl⟩
  have hop := List.all_eq_true.mp h op (Op.mem_all op)
  cases hc : P.contract op with
  | none => simp [Profile.spec, Spec.sigma, hc]
  | some c =>
      simp only [hc, List.all_eq_true] at hop
      simpa [Profile.spec, Spec.sigma, hc] using
        allows_of_allows? (hop x (mem_tuples fun i => hwords (x i)))

end FloatLib.Numerics.Refine
