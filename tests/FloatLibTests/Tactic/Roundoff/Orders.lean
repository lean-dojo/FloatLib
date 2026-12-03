/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Configured
public import FloatLib.Tactic.Roundoff

/-!
# Comparisons of other carriers in index data

Index data may compare stored values, through FloatLib's comparison of configured values or
through a comparison of another carrier that is registered with its law (`Extension.orders`).
These checks cover the rounded reals `Flocq.NF`, whose linear order FloatLib registers, two
carriers of this file registered with a law, one of them with a parameter, and the refusals: a
comparison that is not registered, and registrations whose law does not say that the instance
only compares, by its form, because it holds only under a premise, or because it is about the
instance at one value of a parameter or at a parameter read off an operand.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.RoundoffOrders

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics

/-- The rounded reals of binary32, rounded to nearest even. -/
local notation "Rounded" =>
  Flocq.NF binaryRadix (Model.fexpOf FloatFormat.binary32) Flocq.nearestEven

/-! ## Rounded reals -/

/-- The number of entries below `m`, as a real. The test is the `<` of the linear order. -/
noncomputable def below {n : Nat} (x : Fin n → Rounded) (m : Rounded) : ℝ :=
  (((List.finRange n).countP fun j => decide (x j < m) : Nat) : ℝ)

/-- The count is index data: exact, with itself as the reference. -/
roundoff theorem below_error :=
  fun (n : Nat) (x : Fin n → Rounded) (m : Rounded) => below x m

example (n : Nat) (x : Fin n → Rounded) (m : Rounded) :
    |below x m - (((List.finRange n).countP fun j => decide (x j < m) : Nat) : ℝ)| ≤ 0 :=
  below_error n x m

/-- The number of entries equal to `m`: `==` is built from the decidable equality of the order. -/
noncomputable def ties {n : Nat} (x : Fin n → Rounded) (m : Rounded) : ℝ :=
  (((List.finRange n).countP fun j => x j == m : Nat) : ℝ)

roundoff theorem ties_error :=
  fun (n : Nat) (x : Fin n → Rounded) (m : Rounded) => ties x m

/-- The two orders of the rounded reals are those of their real values, which is the law that
registers them. -/
example (a b : Rounded) : (a ≤ b ↔ a.val ≤ b.val) ∧ (a < b ↔ a.val < b.val) :=
  ⟨Flocq.NF.le_iff_val_le a b, Flocq.NF.lt_iff_val_lt a b⟩

/-! ## A carrier registered here -/

/-- A stored binary32 value under another name. -/
structure Stored where
  /-- The value. -/
  value : Binary32

/-- The order of the stored values. -/
instance : LT Stored := ⟨fun a b => a.value < b.value⟩

/-- Its decision. -/
instance (a b : Stored) : Decidable (a < b) := inferInstanceAs (Decidable (a.value < b.value))

/-- The law: `<` on `Stored` is FloatLib's `<` on the stored values. -/
theorem Stored.lt_iff (a b : Stored) : a < b ↔ a.value < b.value :=
  Iff.rfl

/-- `Stored` compares by its field. -/
@[local roundoff_extension] meta def storedOrder : Roundoff.Extension where
  orders := #[
    { dictionary := ``instLTStored, law := some ``Stored.lt_iff },
    { dictionary := ``instDecidableLtStored }]

/-- The number of entries below `m`, converted to binary32. -/
def storedBelow {n : Nat} (x : Fin n → Stored) (m : Stored) : Binary32 :=
  ExecFloat.Binary.ofRat (((List.finRange n).countP fun j => decide (x j < m) : Nat) : ℚ)

roundoff mixed theorem storedBelow_mixedError :=
  fun (n : Nat) (x : Fin n → Stored) (m : Stored) => (storedBelow x m).toReal

/-- A stored binary32 value with a tag in its type. -/
structure Tagged (tag : Nat) where
  /-- The value. -/
  value : Binary32

/-- The order of the tagged values, for every tag. -/
instance (tag : Nat) : LT (Tagged tag) := ⟨fun a b => a.value < b.value⟩

/-- The law takes the tag, which is a parameter of the instance, and nothing else. -/
theorem Tagged.lt_iff {tag : Nat} (a b : Tagged tag) : a < b ↔ a.value < b.value :=
  Iff.rfl

/-- `Tagged` compares by its field, at every tag. -/
@[local roundoff_extension] meta def taggedOrder : Roundoff.Extension where
  orders := #[{ dictionary := ``instLTTagged, law := some ``Tagged.lt_iff }]

/-! ## Refusals -/

/-- A carrier whose comparison computes a square first. -/
structure Squared where
  /-- The value. -/
  value : Binary32

/-- Not a comparison of stored values. -/
instance : LT Squared := ⟨fun a b => a.value * a.value < b.value⟩

/-- Its decision. -/
instance (a b : Squared) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.value * a.value < b.value))

/-- The number of entries whose square is below `m`. -/
def squaredBelow {n : Nat} (x : Fin n → Squared) (m : Squared) : Binary32 :=
  ExecFloat.Binary.ofRat (((List.finRange n).countP fun j => decide (x j < m) : Nat) : ℚ)

-- Not registered: the count would keep rounded squares in the reference.
/--
error: roundoff: ↑(List.countP (fun j => decide (x j < m)) (List.finRange n)) casts an integer
computed from real or floating-point values, so the reference would keep them; compute it from
index data
-/
#guard_msgs (whitespace := lax) in
roundoff mixed theorem squaredBelow_mixedError :=
  fun (n : Nat) (x : Fin n → Squared) (m : Squared) => (squaredBelow x m).toReal

/-- What the instance does, which is not a comparison of a key of each operand. -/
theorem Squared.lt_iff (a b : Squared) : a < b ↔ a.value * a.value < b.value :=
  Iff.rfl

-- Its law does not have the shape of a comparison of one key of `a` with the same key of `b`.
/--
error: roundoff_extension: `orders` of `squaredOrder`: the law `Squared.lt_iff` does not state
that the relation of `instLTSquared` at `a` and `b` is a comparison of an earlier registration,
of FloatLib, of Lean's library or of Mathlib at a key of `a` and the same key of `b`, where the
key is a registered import, a field or nothing
-/
#guard_msgs (whitespace := lax) in
@[local roundoff_extension] meta def squaredOrder : Roundoff.Extension where
  orders := #[{ dictionary := ``instLTSquared, law := some ``Squared.lt_iff }]

/-- The form of a law of a comparison of stored values, under a premise that never holds. -/
theorem Squared.lt_iff_of_false (h : False) (a b : Squared) : a < b ↔ a.value < b.value :=
  h.elim

-- A law with a premise that the instance does not take proves nothing about the instance.
/--
error: roundoff_extension: `orders` of `squaredFalse`: the law `Squared.lt_iff_of_false` takes
`h : False`, which is not a parameter of `instLTSquared`, so it does not hold wherever the
instance compares
-/
#guard_msgs (whitespace := lax) in
@[local roundoff_extension] meta def squaredFalse : Roundoff.Extension where
  orders := #[{ dictionary := ``instLTSquared, law := some ``Squared.lt_iff_of_false }]

/-- A true law under a premise on an operand: where the square of `a` is `a`, the instance
compares the stored values. -/
theorem Squared.lt_iff_of_mul_self_eq (a b : Squared) (h : a.value * a.value = a.value) :
    a < b ↔ a.value < b.value := by
  change a.value * a.value < b.value ↔ a.value < b.value
  rw [h]

-- Nor does a law that holds only for some operands.
/--
error: roundoff_extension: `orders` of `squaredConditional`: the law
`Squared.lt_iff_of_mul_self_eq` takes `h : a.value * a.value = a.value`, which is not a parameter
of `instLTSquared`, so it does not hold wherever the instance compares
-/
#guard_msgs (whitespace := lax) in
@[local roundoff_extension] meta def squaredConditional : Roundoff.Extension where
  orders := #[{ dictionary := ``instLTSquared, law := some ``Squared.lt_iff_of_mul_self_eq }]

/-- An order of the stored values with a parameter: with `false` it compares a square. -/
@[instance_reducible] def chooseOrder (plain : Bool) : LT Stored :=
  ⟨fun a b => if plain then a.value < b.value else a.value * a.value < b.value⟩

/-- The law of `chooseOrder true` alone. -/
theorem chooseOrder_true (a b : Stored) :
    @LT.lt Stored (chooseOrder true) a b ↔ a.value < b.value :=
  Iff.rfl

-- A law at one value of a parameter says nothing about the instance at another: registered,
-- it would let `chooseOrder false`, which rounds a square, pass for a comparison of stored values.
/--
error: roundoff_extension: `orders` of `chosenOrder`: the law `chooseOrder_true` applies
`chooseOrder` to `true`, which is not a variable of the law that stands for that parameter alone,
so the law says nothing about `chooseOrder` at another argument
-/
#guard_msgs (whitespace := lax) in
@[local roundoff_extension] meta def chosenOrder : Roundoff.Extension where
  orders := #[{ dictionary := ``chooseOrder, law := some ``chooseOrder_true }]

/-- An order with a parameter of the carrier, which it ignores. -/
@[instance_reducible] def anchoredOrder (_anchor : Stored) : LT Stored :=
  ⟨fun a b => a.value < b.value⟩

/-- A law at the parameter that is the left operand. -/
theorem anchoredOrder_self (a b : Stored) :
    @LT.lt Stored (anchoredOrder a) a b ↔ a.value < b.value :=
  Iff.rfl

-- Nor does a law whose instance is read off an operand cover the instance elsewhere.
/--
error: roundoff_extension: `orders` of `anchored`: the law `anchoredOrder_self` applies
`anchoredOrder` to `a`, which is not a variable of the law that stands for that parameter alone,
so the law says nothing about `anchoredOrder` at another argument
-/
#guard_msgs (whitespace := lax) in
@[local roundoff_extension] meta def anchored : Roundoff.Extension where
  orders := #[{ dictionary := ``anchoredOrder, law := some ``anchoredOrder_self }]

-- An instance without a law must be the decision of a relation registered before it.
/--
error: roundoff_extension: `orders` of `squaredDecision`: `instDecidableLtSquared` decides a
relation that is not registered before it
-/
#guard_msgs (whitespace := lax) in
@[local roundoff_extension] meta def squaredDecision : Roundoff.Extension where
  orders := #[{ dictionary := ``instDecidableLtSquared }]

end FloatLibTests.Conformance.BinaryInterchange.RoundoffOrders
