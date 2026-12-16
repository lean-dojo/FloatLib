/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import Mathlib.Data.Nat.Find -- shake: keep (public reexport)

/-!
# Natural-number search that Lean's kernel can run

`findLeast predicate exists_value` is the least natural number that satisfies a decidable
predicate, given a proof that one does. It is Mathlib's `Nat.find` (`findLeast_eq_find`), with
one difference that matters to Lean's kernel: the kernel can run the search.

`Nat.find` searches by well-founded recursion, which the kernel does not reduce, as
`WellFounded.fix` is defined through `Classical.choice`. `findLeastWithFuel` tests at most `fuel`
consecutive candidates by structural recursion, which the kernel reduces without looking at the
proof `exists_value`, and returns `Nat.find exists_value` when they run out. So the kernel computes
the result when the least witness is below `start + fuel` and the predicate's decision reduces;
beyond that the fallback keeps the result correct, but the kernel does not compute it.
`findLeastFrom` gives it `2 ^ 64` steps.

`findWithPrefix` tests a finite prefix with a list search first and continues with the search
of `findLeastFrom` behind it. The prefix length never restricts the result
(`findWithPrefix_eq_find`).
-/

@[expose] public section

namespace FloatLib.Numerics

/--
The least natural number that satisfies `predicate`, searched upward from `start`, below which
no number satisfies it. It tests at most `fuel` consecutive candidates, by structural recursion on
`fuel`, which Lean's kernel reduces, and returns `Nat.find exists_value` when they run out: that
fallback keeps the specification, but the kernel does not reduce it.
-/
def findLeastWithFuel (predicate : Nat → Prop) [DecidablePred predicate]
    (exists_value : ∃ n, predicate n) :
    (fuel start : Nat) → (∀ k < start, ¬predicate k) →
      { n // predicate n ∧ ∀ m < n, ¬predicate m }
  | 0, _, _ =>
    ⟨Nat.find exists_value, Nat.find_spec exists_value, fun _ h => Nat.find_min exists_value h⟩
  | fuel + 1, start, below =>
    if holds : predicate start then ⟨start, holds, below⟩
    else
      findLeastWithFuel predicate exists_value fuel (start + 1) fun n hn =>
        (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn)).elim (below n) fun e => e ▸ holds

/--
The least natural number that satisfies `predicate`, searched upward from `start`, below which
no number satisfies it: `findLeastWithFuel` with `2 ^ 64` steps.
-/
def findLeastFrom (predicate : Nat → Prop) [DecidablePred predicate]
    (exists_value : ∃ n, predicate n) (start : Nat) (below : ∀ k < start, ¬predicate k) :
    { n // predicate n ∧ ∀ m < n, ¬predicate m } :=
  findLeastWithFuel predicate exists_value (2 ^ 64) start below

/--
The least natural number that satisfies `predicate`: `Nat.find` (`findLeast_eq_find`) using
the kernel search of `findLeastFrom`.
-/
def findLeast (predicate : Nat → Prop) [DecidablePred predicate]
    (exists_value : ∃ n, predicate n) : Nat :=
  (findLeastFrom predicate exists_value 0 fun _ h => absurd h (Nat.not_lt_zero _)).val

/--
Find the least satisfying natural, inspecting a finite prefix with a list search before the
search of `findLeastFrom` from the end of the prefix.
-/
def findWithPrefix (predicate : Nat → Prop) [DecidablePred predicate]
    (exists_value : ∃ n, predicate n) (count : Nat) : Nat :=
  match h : (List.range count).find? (fun n => decide (predicate n)) with
  | some n => n
  | none =>
      (findLeastFrom predicate exists_value count fun k hk hpk =>
        absurd (decide_eq_true hpk)
          (List.find?_eq_none.mp h k (List.mem_range.mpr hk))).val

end FloatLib.Numerics
