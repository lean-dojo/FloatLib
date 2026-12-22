/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import Mathlib.Data.Fintype.Card


/-!
# Declared zero in exact numerical domains

Checked arithmetic needs a way to recognize every representation that should behave as zero. That
depends on the domain. Structural equality is enough for an ordinary exact domain, but a carrier may
deliberately keep distinctions that its arithmetic forgets. `SignedRat`, for example, has separate
positive and negative zeros.

`ExactZero` makes that choice a declared, executable predicate. The class guarantees only that
canonical `0` is included, and each concrete domain provides bridge theorems connecting its declared
predicate to the numerical meaning of the representation. Generic algorithms branch on this
capability and nothing else.

Checked division asks a second question: whether a divisor has a quotient. `ExactDivisor` answers
it. On a scalar domain the rejected divisors are the declared zeros, and a block of values, which
divides element by element, is rejected when one of its elements is.
-/

@[expose] public section

namespace FloatLib.Numerics

universe u

/-- A decidable predicate declaring which exact values checked arithmetic treats as zero. -/
class ExactZero (Exact : Type u) [Zero Exact] where
  /-- Proposition saying that checked arithmetic should treat an exact value as zero. -/
  IsZero : Exact → Prop
  /-- The domain's canonical `0` is included in the declared zero values. -/
  zero_is_zero : IsZero 0
  /-- Executable decision procedure for the declared zero predicate. -/
  decidableIsZero : DecidablePred IsZero

namespace ExactZero

variable {Exact : Type u} [Zero Exact]

/--
Use ordinary equality when the domain's Boolean equality is lawful.

The low priority lets a domain with several zero representations install its own declared-zero
relation.
-/
instance (priority := low) ofLawfulBEq [BEq Exact] [LawfulBEq Exact] : ExactZero Exact where
  IsZero value := value = 0
  zero_is_zero := rfl
  decidableIsZero value := instDecidableEqOfLawfulBEq value 0

/-- Decide whether an exact value satisfies its domain's declared zero predicate. -/
@[inline] def test [self : ExactZero Exact] (value : Exact) : Bool :=
  @decide (self.IsZero value) (self.decidableIsZero value)

/-- The executable zero test decides the exact domain's declared proposition. -/
@[simp, grind =] theorem test_eq_true_iff [self : ExactZero Exact] (value : Exact) :
    test value = true ↔ self.IsZero value := by
  simp [test]

/-- A failed executable zero test is the negation of the domain's declared zero proposition. -/
@[simp, grind =] theorem test_eq_false_iff [self : ExactZero Exact] (value : Exact) :
    test value = false ↔ ¬self.IsZero value := by
  simp [test]

/-- Every exact domain's canonical zero passes its zero test. -/
@[simp, grind =] theorem test_zero [self : ExactZero Exact] :
    test (0 : Exact) = true :=
  (test_eq_true_iff 0).2 self.zero_is_zero

end ExactZero

/-- A decidable predicate declaring which exact values checked division rejects as divisors. -/
class ExactDivisor (Exact : Type u) [Zero Exact] where
  /-- Proposition saying that checked division has no quotient by an exact value. -/
  Rejects : Exact → Prop
  /-- The domain's canonical `0` is rejected. -/
  rejects_zero : Rejects 0
  /-- Executable decision procedure for the rejected divisors. -/
  decidableRejects : DecidablePred Rejects

namespace ExactDivisor

variable {Exact : Type u} [Zero Exact]

/-- Division rejects the declared zeros of a domain that states no other rule. -/
instance (priority := low) ofExactZero [self : ExactZero Exact] : ExactDivisor Exact where
  Rejects := self.IsZero
  rejects_zero := self.zero_is_zero
  decidableRejects := self.decidableIsZero

/--
A block of exact values divides element by element, so it is rejected when one of its elements is,
since that element has no quotient, and when it has no elements.
-/
instance ofElements {ι : Type*} [Fintype ι] [self : ExactDivisor Exact] :
    ExactDivisor (ι → Exact) where
  Rejects value := Fintype.card ι = 0 ∨ ∃ i, self.Rejects (value i)
  rejects_zero := (Fintype.card ι).eq_zero_or_pos.imp_right fun h =>
    (Fintype.card_pos_iff.mp h).elim fun i => ⟨i, self.rejects_zero⟩
  decidableRejects value :=
    let (i : ι) : Decidable (self.Rejects (value i)) := self.decidableRejects (value i)
    inferInstance

/-- Decide whether checked division rejects an exact value as a divisor. -/
@[inline] def test [self : ExactDivisor Exact] (value : Exact) : Bool :=
  @decide (self.Rejects value) (self.decidableRejects value)

/-- The executable divisor test decides the domain's declared proposition. -/
@[simp, grind =] theorem test_eq_true_iff [self : ExactDivisor Exact] (value : Exact) :
    test value = true ↔ self.Rejects value := by
  simp [test]

/-- A failed divisor test is the negation of the domain's declared proposition. -/
@[simp, grind =] theorem test_eq_false_iff [self : ExactDivisor Exact] (value : Exact) :
    test value = false ↔ ¬self.Rejects value := by
  simp [test]

/-- On a domain that rejects its declared zeros, the rejected divisors are those zeros. -/
@[simp, grind =] theorem rejects_iff_isZero [self : ExactZero Exact] (value : Exact) :
    (ofExactZero (self := self)).Rejects value ↔ self.IsZero value :=
  Iff.rfl

/-- A block is a rejected divisor exactly when it is empty or one of its elements is rejected. -/
theorem rejects_block_iff {ι : Type*} [Fintype ι] [self : ExactDivisor Exact] (value : ι → Exact) :
    ofElements.Rejects value ↔ IsEmpty ι ∨ ∃ i, self.Rejects (value i) :=
  or_congr_left Fintype.card_eq_zero_iff

end ExactDivisor
end FloatLib.Numerics
