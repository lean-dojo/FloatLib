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
`probes`. The search of an operation, `Profile.refutingProbe? S A P Q op`, gives the position of a
tuple of probes with a `Profile.counterexample?`, the first at which `P` gives a reference result if
there is one and else the first, where the contracts of `op` fail `Profile.checkOp`.
`Profile.refutation?` takes the first operation at which the search gives one, and
`Profile.not_refines_of_counterexample?` turns it into a proof, which the kernel checks by
evaluation. The search is a heuristic over a fixed list, so `none` proves nothing. At each input it
tries the results near the reference results, of a stochastic first contract at each of its
outcomes (`Contract.entropies`), and it finds no counterexample against a stochastic second
contract, which `violates` never refutes.

`Profile.compare S A P Q found` writes the comparison of two profiles, operation by operation, from
`found`, what the search of each operation found: the verdict, the contract fields that differ, and
the counterexample, a result the first allows with the results the second allows there. With no
steps those are the reference results of the second, its result alone or, under stochastic
rounding, each of its outcomes, and at a zero result the zero of one sign. With steps they are the
words within the steps of one of them, and around a zero result in a format with two zeros the
words within the steps of either zero, and the line names both zeros. So one search of each
operation gives both the comparison and the refutation.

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

/-- The `i`-th function `Fin n → α` with values among `pick 0, …, pick (k - 1)`, for `i < k ^ n`, in
the order of `tuples [pick 0, …, pick (k - 1)] n`, built alone: the digits of `i` in base `k`, the
most significant first, pick the values, each once. -/
def tupleAt {α : Type} (k : ℕ) (pick : ℕ → α) : (n : ℕ) → ℕ → Fin n → α
  | 0, _ => Fin.elim0
  | n + 1, i => Fin.cons (pick (i / k ^ n)) (tupleAt k pick n (i % k ^ n))

/-- The `i`-th tuple of probes of `S` for `op`, in the order of `tuples S.probes op.arity`, as a
proof names a witness; the zero `S.zero false` everywhere past the last one. -/
def probeTuple (S : Arithmetic) (op : Op) (i : ℕ) : Fin op.arity → S.Word :=
  let probes := S.probes
  if i < probes.length ^ op.arity then
    tupleAt probes.length (probes.getD · (S.zero false)) op.arity i
  else fun _ => S.zero false

/-- The search of `op`: the position of a probe tuple of `op` with a counterexample, the first one
at which `P`'s contract gives a reference result if there is one, which makes the more telling
report, and else the first one. One pass over the positions in the order of `tuples`, which reads
the probes once, builds each tuple only when it reaches it (`tupleAt`, as `probeTuple` does) and
stops at the first of the first kind.
An operation whose contracts pass `Profile.checkOp` is not searched: they refine, and the search
gives `none`. -/
def Profile.refutingProbe? (S A : Arithmetic) (P Q : Profile) (op : Op) : Option ℕ :=
  let defined (x : Fin op.arity → S.Word) := match P.contract op with
    | some c => (reference S A c op x 0).isSome
    | none => false
  -- The probes, read once; position `i` is the tuple `probeTuple S op i`.
  let probes := S.probes.toArray
  let rec
    /-- `go n i fallback` searches the `n` positions from `i` on, with `fallback` the first
    counterexample found so far at which `P`'s contract gives no reference result. -/
    go : ℕ → ℕ → Option ℕ → Option ℕ
    | 0, _, fallback => fallback
    | n + 1, i, fallback =>
        let x := tupleAt probes.size (probes.getD · (S.zero false)) op.arity i
        if (Profile.counterexample? S A P Q op x).isSome then
          if defined x then some i else go n (i + 1) (fallback.orElse fun _ => some i)
        else go n (i + 1) fallback
  if P.checkOp Q op then none else go (probes.size ^ op.arity) 0 none

/-- The first refutation in `found`, a search of each operation such as
`Profile.refutingProbe? S A P Q`: the first operation of `Op.all` at which `found` gives the
position of a probe tuple, with that position. It calls `found` operation by operation and stops at
the first that gives one. -/
def Profile.refutation? (found : Op → Option ℕ) : Option (Op × ℕ) :=
  Op.all.findSome? fun op => (found op).map (op, ·)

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

/-- What `c` allows at the `i`-th probe tuple, as text, from its reference results at the
entropies of `Contract.entropies`, which for stochastic rounding are each of its outcomes and
otherwise the one result `c.policy` gives (`Contract.allows?` reads the same ones): those results
alone with no steps, and the results within `c.steps` steps of one of them otherwise. Around a zero
result of a format with two zeros these are the words within the steps of either zero
(`Arithmetic.within_zero_iff`), so both zeros are named. `anything` where the reference result is
undefined. -/
def allowedText (S A : Arithmetic) (c : Contract) (op : Op) (i : ℕ) : String :=
  let x := probeTuple S op i
  let results := ((entropies S A c op x).filterMap (reference S A c op x)).eraseDups
  let named (b : A.Word) : List A.Word :=
    if (b = A.zero true ∨ b = A.zero false) ∧ A.zero true ≠ A.zero false then
      [A.zero false, A.zero true]
    else [b]
  let text (ws : List A.Word) := " or ".intercalate (ws.eraseDups.map A.text)
  if results.isEmpty then "anything"
  else if c.steps = 0 then s!"only {text results}"
  else s!"only results within {c.steps} steps of {text (results.flatMap named)}"

/-- The counterexample at the `i`-th probe tuple, as text: a result the first profile allows, and
what `cQ`, the contract of the second, allows there. -/
def counterexampleText (S A : Arithmetic) (P Q : Profile) (op : Op) (cQ : Contract) (i : ℕ) :
    String :=
  match Profile.counterexample? S A P Q op (probeTuple S op i) with
  | some r =>
      s!"at {operandsText S op i} the first allows {A.text r}; the second allows " ++
        allowedText S A cQ op i
  | none => s!"at {operandsText S op i}"

/-- The comparison of `P` with `Q` at `op`, from `found`, what the search of `op`
(`Profile.refutingProbe? S A P Q op`) found: the verdict, then one indented line for each contract
field that differs and for the counterexample at the probe tuple that `found` names. -/
def Profile.compareOp (S A : Arithmetic) (P Q : Profile) (op : Op) (found : Option ℕ) : String :=
  let lines (verdict : String) (rest : List String) :=
    "\n".intercalate ((op.name ++ ": " ++ verdict) :: rest.map ("  " ++ ·))
  match Q.contract op, P.contract op with
  | none, _ => lines "the second promises nothing" []
  | some cQ, none =>
      lines "missing in the first" (found.toList.map (counterexampleText S A P Q op cQ))
  | some cQ, some cP =>
      let diff := cP.differences cQ
      if cP.check cQ then lines "refines" diff
      else match found with
        | some i => lines "does not refine" (diff ++ [counterexampleText S A P Q op cQ i])
        | none => lines "not settled by the check or the probes" diff

/-- The comparison of `P` with `Q`, operation by operation, from `found`, what the search of each
operation found: `Profile.compare S A P Q (Profile.refutingProbe? S A P Q)` searches each operation
once. -/
def Profile.compare (S A : Arithmetic) (P Q : Profile) (found : Op → Option ℕ) : String :=
  "\n".intercalate (Op.all.map fun op => Profile.compareOp S A P Q op (found op))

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
        allows?_iff.mp (hop x (mem_tuples fun i => hwords (x i)))

end FloatLib.Numerics.Refine
