/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Refine.Basic
public import FloatLib.Numerics.Operation.Context
public import FloatLib.Numerics.Core.Value
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Ring.Rat

/-!
# Arithmetic contracts for any format

A standard, an instruction set or a library documents what its arithmetic may return. IEEE 754
asks for the correctly rounded result; a flush-to-zero mode reads subnormal operands as zeros
(DAZ) or flushes tiny results (FTZ); a library function is documented within a few steps of the
correct result. A `Contract` states such a promise as data, for one operation:

* `policy`: the rounding direction, the overflow rule and the underflow rule of the result;
* `flushInputs`: whether a subnormal operand is read as the zero of its sign (DAZ);
* `steps`: how many words of the format the result may lie from the result `policy` gives.

A contract means something in a format, given as an `Arithmetic`: the value of each word, its
zeros, the rounding of an exact value under a policy, and the successor of each word. Every format
has one. `Table.arithmetic` builds it from a list of the values of the words, so a new format,
designed by hand or by a program, needs nothing else; a family with its own exact rounding supplies
it directly, as the binary formats do (`BinaryInterchange.Model.arithmetic`).

`Contract.Allows S A c op` is the meaning, a `Spec` from operands in format `S` to results in format
`A`: when the operands, as `c` reads them, are finite and the exact result of `op` is defined and
rounded by `A`, the result is within `c.steps` steps of that rounding (for stochastic rounding, of
one of its outcomes). An exact zero result takes the sign of IEEE 754-2019 §6.3. Otherwise the
result is unconstrained: the contracts compare the arithmetic of finite values, not the
special-value rules. A step is one word, which is not one ulp everywhere: one step past the
largest finite value reaches infinity, and the two zeros are no steps apart from anything but
themselves.

`Contract.Refines S A op c₁ c₂` is `Refines Eq Eq` between the two specs: every result `c₁`
allows, `c₂` allows too, so every property of the results of `c₂` holds for those of `c₁`. Two
computations settle it in many cases, and neither settles it in the others:

* `Contract.refines_of_check`: `c₁.check c₂` (the same policy and input rule, and no more steps)
  proves refinement in every pair of formats;
* `Profile.not_refines_of_counterexample?` proves that it fails, from one input where a result
  the first contract allows is one the second forbids.

For one observed output, `Contract.not_allows_of_violates` proves from `violates S A c op x r` that
`r` is not a result `c` allows at `x`, and `Contract.allows_of_allows?` proves from `allows?` that
it is.

The operations are those of IEEE 754-2019 §5.4.1 with an exact result that a rational or the
square root of a rational gives: addition, subtraction, multiplication, division, fused
multiply-add, square root, and conversion from the operand format to the result format.
-/

@[expose] public section

namespace FloatLib.Numerics.Refine

/-! ## Formats -/

/-- An exact result: a rational, or the square root of a nonnegative rational. -/
inductive Exact where
  /-- The rational `q`. -/
  | rat (q : ℚ)
  /-- The square root of the rational `q ≥ 0`. -/
  | sqrt (q : ℚ)
  deriving DecidableEq, Repr

/-- Whether an exact result is zero. -/
def Exact.isZero : Exact → Bool
  | .rat q | .sqrt q => q == 0

/--
What the contracts need of a format: its words and their values, its zeros, how it rounds an exact
value, and the order of its words. `Table.arithmetic` builds one from the values of the words.
-/
structure Arithmetic where
  /-- The words of the format. -/
  Word : Type
  /-- Words can be compared. -/
  [decEq : DecidableEq Word]
  /-- The value of a word: a rational, an infinity, or a NaN or other exceptional value. -/
  value : Word → NumericalValue ℚ
  /-- The sign bit of a word. -/
  signBit : Word → Bool
  /-- The zero of a sign, or the one zero of a format without signed zeros. -/
  zero : Bool → Word
  /-- A word read with subnormals as zeros (DAZ); the word itself in a format without them. -/
  flush : Word → Word
  /-- The rounding of a nonzero exact value under a policy, with entropy for stochastic rounding;
  `none` where the format gives no rounding. -/
  round : QuantizationPolicy → ℕ → Exact → Option Word
  /-- A rounding that is not stochastic does not use the entropy. -/
  round_entropy : ∀ p e v, p.rounding ≠ .stochastic → round p e v = round p 0 v
  /-- Whether a rounding is defined does not depend on the entropy. -/
  round_isSome : ∀ p e v, (round p e v).isSome = (round p 0 v).isSome
  /-- The next word up. -/
  next : Word → Word
  /-- The next word down. -/
  prev : Word → Word
  /-- Words where rounding rules differ, which the search for refutations tries. -/
  probes : List Word
  /-- The text of a word in reports. -/
  text : Word → String

attribute [instance] Arithmetic.decEq

namespace Arithmetic

variable (A : Arithmetic)

/-- `x` and `y` are at most `k` words apart: one is reached from the other by at most `k`
applications of `next`. -/
def Within (k : ℕ) (x y : A.Word) : Prop :=
  ∃ j ≤ k, A.next^[j] x = y ∨ A.next^[j] y = x

/-- `Within`, computed by trying every number of steps up to `k`. -/
def within? (k : ℕ) (x y : A.Word) : Bool :=
  (List.range (k + 1)).any fun j => A.next^[j] x == y || A.next^[j] y == x

variable {A}

/-- `within?` computes `Within`. -/
theorem within?_iff {k : ℕ} {x y : A.Word} : A.within? k x y = true ↔ A.Within k x y := by
  simp [within?, Within, List.any_eq_true, Nat.lt_succ_iff]

/-- Every word is within `k` steps of itself. -/
theorem Within.refl (k : ℕ) (x : A.Word) : A.Within k x x :=
  ⟨0, Nat.zero_le k, Or.inl rfl⟩

/-- Being within `k` steps is monotone in `k`. -/
theorem Within.mono {k k' : ℕ} {x y : A.Word} (h : A.Within k x y) (hk : k ≤ k') :
    A.Within k' x y :=
  let ⟨j, hj, h⟩ := h; ⟨j, hj.trans hk, h⟩

/-- The words the searches try as results within `k` steps of `a`: its iterates of `next` and
`prev`. Some of them may not be within `k` steps (`prev` of `+0` is the negative least
subnormal, which no `next` step from `+0` reaches), so a search keeps only those `within?`
accepts. -/
def candidates (A : Arithmetic) (k : ℕ) (a : A.Word) : List A.Word :=
  (List.range (k + 1)).flatMap fun j => [A.next^[j] a, A.prev^[j] a]

end Arithmetic

/-! ## Operations -/

/-- The operations a contract describes. -/
inductive Op where
  /-- `x + y`. -/
  | add
  /-- `x - y`. -/
  | sub
  /-- `x * y`. -/
  | mul
  /-- `x / y`. -/
  | div
  /-- `x * y + z`, rounded once. -/
  | fma
  /-- `√x`. -/
  | sqrt
  /-- The operand converted to the result format. -/
  | cast
  deriving DecidableEq, Repr

/-- Reconstruct an `Op` constructor from its constructor index. -/
add_decl_doc Op.ofNat_ctorIdx

namespace Op

/-- The number of operands. -/
@[reducible] def arity : Op → ℕ
  | .fma => 3
  | .sqrt | .cast => 1
  | _ => 2

/-- Every operation, in a fixed order. -/
def all : List Op := [.add, .sub, .mul, .div, .fma, .sqrt, .cast]

/-- Every operation is in `all`. -/
theorem mem_all (op : Op) : op ∈ all := by
  cases op <;> simp [all]

/-- The name of an operation. -/
def name : Op → String
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"
  | .div => "div"
  | .fma => "fma"
  | .sqrt => "sqrt"
  | .cast => "cast"

/-- The exact result on rational operands; `none` for a zero divisor or a negative radicand. -/
def exact : (op : Op) → (Fin op.arity → ℚ) → Option Exact
  | .add, q => some (.rat (q 0 + q 1))
  | .sub, q => some (.rat (q 0 - q 1))
  | .mul, q => some (.rat (q 0 * q 1))
  | .div, q => if q 1 = 0 then none else some (.rat (q 0 / q 1))
  | .fma, q => some (.rat (q 0 * q 1 + q 2))
  | .sqrt, q => if q 0 < 0 then none else some (.sqrt (q 0))
  | .cast, q => some (.rat (q 0))

/--
The sign of an exact zero result (IEEE 754-2019 §6.3), from the operand values `q` and signs `s`.
A sum of two zeros of one sign keeps that sign; any other exact zero sum is `+0`, or `-0` when
`down` (rounding toward negative infinity). A zero product or quotient has the sign of the
exclusive or of the operand signs; the square root and the conversion of a zero keep its sign.
-/
def zeroSign : (op : Op) → (down : Bool) → (Fin op.arity → Bool) → (Fin op.arity → ℚ) → Bool
  | .add, down, s, q => if q 0 = 0 ∧ q 1 = 0 ∧ s 0 = s 1 then s 0 else down
  | .sub, down, s, q => if q 0 = 0 ∧ q 1 = 0 ∧ s 0 = !s 1 then s 0 else down
  | .mul, _, s, _ => s 0 ^^ s 1
  | .div, _, s, _ => s 0 ^^ s 1
  | .fma, down, s, q =>
      if (q 0 = 0 ∨ q 1 = 0) ∧ q 2 = 0 ∧ (s 0 ^^ s 1) = s 2 then s 2 else down
  | .sqrt, _, s, _ => s 0
  | .cast, _, s, _ => s 0

end Op

/-! ## Contracts -/

/-- What one operation may return on finite operands; see the module documentation. -/
structure Contract where
  /-- Rounding direction, overflow rule and underflow rule of the result. -/
  policy : QuantizationPolicy := {}
  /-- Read a subnormal operand as the zero of its sign. -/
  flushInputs : Bool := false
  /-- The allowed distance, in words, from the result that `policy` gives. -/
  steps : ℕ := 0
  deriving DecidableEq, Repr

namespace Contract

variable (S A : Arithmetic)

/-- The operand as a contract reads it. -/
def operand (c : Contract) (x : S.Word) : S.Word :=
  if c.flushInputs then S.flush x else x

/--
The result that `c.policy` gives for `op` at `x`, with `entropy` for stochastic rounding: the exact
result of the operands as `c` reads them, rounded once by `A`. `none` when an operand is not
finite, the exact result is undefined, or `A` gives no rounding.
-/
def reference (c : Contract) (op : Op) (x : Fin op.arity → S.Word) (entropy : ℕ) :
    Option A.Word :=
  let y := fun i => operand S c (x i)
  if (List.finRange op.arity).all fun i => (S.value (y i)).finite?.isSome then
    let q := fun i => ((S.value (y i)).finite?).getD 0
    match op.exact q with
    | none => none
    | some v =>
        if v.isZero then
          some (A.zero (op.zeroSign (c.policy.rounding == .down) (fun i => S.signBit (y i)) q))
        else
          A.round c.policy entropy v
  else
    none

/-- The results `c` allows for `op`: within `c.steps` steps of the reference result for some
entropy, and every result where the reference result is undefined. -/
def Allows (c : Contract) (op : Op) : Spec (Fin op.arity → S.Word) A.Word := fun x r =>
  (∀ entropy, reference S A c op x entropy = none) ∨
    ∃ entropy ref, reference S A c op x entropy = some ref ∧ A.Within c.steps r ref

/-- Every result `c₁` allows for `op` from operands in `S` to results in `A`, `c₂` allows too. -/
def Refines (op : Op) (c₁ c₂ : Contract) : Prop :=
  Refine.Refines Eq Eq (Allows S A c₁ op) (Allows S A c₂ op)

variable {S A}

/-! ## Proving refinement -/

/-- The sufficient check: the same policy and input rule, and at most as many steps. -/
def check (c₁ c₂ : Contract) : Bool :=
  c₁.policy == c₂.policy && c₁.flushInputs == c₂.flushInputs && decide (c₁.steps ≤ c₂.steps)

/-- The reference result depends on the policy and the input rule only. -/
theorem reference_congr {c₁ c₂ : Contract} (hp : c₁.policy = c₂.policy)
    (hf : c₁.flushInputs = c₂.flushInputs) (op : Op) (x : Fin op.arity → S.Word)
    (entropy : ℕ) : reference S A c₁ op x entropy = reference S A c₂ op x entropy := by
  obtain ⟨p₁, f₁, s₁⟩ := c₁
  obtain ⟨p₂, f₂, s₂⟩ := c₂
  cases hp
  cases hf
  rfl

/-- `check` proves refinement, for every operation and every pair of formats. -/
theorem refines_of_check {c₁ c₂ : Contract} (h : c₁.check c₂ = true) (op : Op) :
    Refines S A op c₁ c₂ := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hp, hf⟩, hs⟩ := h
  refine Refine.Refines.of_le fun x r hr => ?_
  rcases hr with hnone | ⟨entropy, ref, href, hw⟩
  · exact Or.inl fun e => (reference_congr hp hf op x e).symm.trans (hnone e)
  · exact Or.inr ⟨entropy, ref, (reference_congr hp hf op x entropy).symm.trans href, hw.mono hs⟩

/-! ## Refuting refinement -/

/-- A contract whose rounding is not stochastic has a reference result that does not depend on
the entropy. -/
theorem reference_entropy {c : Contract} (h : c.policy.rounding ≠ .stochastic) (op : Op)
    (x : Fin op.arity → S.Word) (entropy : ℕ) :
    reference S A c op x entropy = reference S A c op x 0 := by
  simp only [reference, A.round_entropy _ entropy _ h]

/-- Whether the reference result is defined does not depend on the entropy. -/
theorem reference_eq_none_iff {c : Contract} {op : Op} {x : Fin op.arity → S.Word}
    {entropy : ℕ} : reference S A c op x entropy = none ↔ reference S A c op x 0 = none := by
  unfold reference
  dsimp only
  split
  · split
    · simp
    · split
      · simp
      · rw [← Option.not_isSome_iff_eq_none, ← Option.not_isSome_iff_eq_none, A.round_isSome]
  · simp

/--
The result `r` of `op` at `x` lies outside what `c` allows: `c` rounds deterministically, its
reference result is defined, and `r` is more than `c.steps` steps from it. This is the check of
one observed output against a contract.
-/
def violates (S A : Arithmetic) (c : Contract) (op : Op) (x : Fin op.arity → S.Word) (r : A.Word) :
    Bool :=
  c.policy.rounding != .stochastic &&
    match reference S A c op x 0 with
    | some a => !A.within? c.steps r a
    | none => false

/-- The result `r` of `op` at `x` is one `c` allows: within `c.steps` steps of the reference result
with entropy `0`, or anything where the reference result is undefined. -/
def allows? (S A : Arithmetic) (c : Contract) (op : Op) (x : Fin op.arity → S.Word) (r : A.Word) :
    Bool :=
  match reference S A c op x 0 with
  | some a => A.within? c.steps r a
  | none => true

/-- A result that `allows?` accepts is one the contract allows. -/
theorem allows_of_allows? {c : Contract} {op : Op} {x : Fin op.arity → S.Word} {r : A.Word}
    (h : allows? S A c op x r = true) : Allows S A c op x r := by
  unfold allows? at h
  split at h
  next a ha => exact Or.inr ⟨0, a, ha, Arithmetic.within?_iff.mp h⟩
  next ha => exact Or.inl fun _ => reference_eq_none_iff.mpr ha

/-- A result that `violates` the contract is not one it allows. -/
theorem not_allows_of_violates {c : Contract} {op : Op} {x : Fin op.arity → S.Word}
    {r : A.Word} (h : violates S A c op x r = true) : ¬ Allows S A c op x r := by
  simp only [violates, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨hdet, h⟩ := h
  split at h
  next a ha =>
    rintro (hnone | ⟨e, ref, he, hw⟩)
    · simp [hnone 0] at ha
    · rw [reference_entropy hdet, ha, Option.some.injEq] at he
      subst he
      simp [Arithmetic.within?_iff.mpr hw] at h
  next => simp at h

end Contract

end FloatLib.Numerics.Refine
