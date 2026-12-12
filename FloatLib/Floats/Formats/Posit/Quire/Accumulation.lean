/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.Posit.Quire.Capacity

import Batteries.Data.List.Lemmas
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

/-!
# Exact accumulation loops in a standard posit quire

`Capacity` bounds one signed coefficient sum, and this module turns those bounds into theorems
about the loops a program actually runs. Such a loop folds `qMulAdd` over a list of posit pairs, or
`qAddP` over a list of posits, starting from the zero quire.

Stay below the Posit Standard's term limits (`productSumTermLimit = 2^31` exact products, or
`positSumTermLimit format = 2^(23 + 4n)` posit addends) and every intermediate quire is ordinary,
so the loop never produces quire NaR and the final quire denotes the exact rational sum.

Two helpers, `exactValues?` and `exactProducts?`, collect the exact rational terms of a list. They
return `some` exactly when no input is NaR, and that is the one hypothesis a caller supplies besides
the term count.

## References

* Posit Working Group, *Standard for Posit Arithmetic (2022)*, March 2, 2022,
  Sections 3.4 and 5.11, <https://posithub.org/docs/posit_standard-2.pdf>.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.Posit.Quire.Model

open FloatLib.Numerics

variable {format : Format}

/-- Exact rational values of a list of posits, or `none` when some entry is NaR. -/
def exactValues? :
    List (FloatLib.Floats.Formats.Posit.Model format) → Option (List Rat)
  | [] => some []
  | addend :: rest => do
      let value ← addend.toRat?
      let values ← exactValues? rest
      pure (value :: values)

/-- Exact rational products of a list of posit pairs, or `none` when some entry is NaR. -/
def exactProducts? :
    List (FloatLib.Floats.Formats.Posit.Model format ×
      FloatLib.Floats.Formats.Posit.Model format) → Option (List Rat)
  | [] => some []
  | pair :: rest => do
      let left ← pair.1.toRat?
      let right ← pair.2.toRat?
      let products ← exactProducts? rest
      pure (left * right :: products)

/-- `exactValues? addends` equals `addends.mapM Posit.Model.toRat?`. -/
theorem exactValues?_eq_mapM (addends : List (Posit.Model format)) :
    exactValues? addends = addends.mapM Posit.Model.toRat? := by
  induction addends with
  | nil => rfl
  | cons addend rest ih => rw [exactValues?, List.mapM_cons, ih]

/-- `exactProducts? pairs` equals `pairs.mapM` applied to the exact rational product of each
decoded pair; it returns `none` if either operand of any pair is NaR. -/
theorem exactProducts?_eq_mapM (pairs : List (Posit.Model format × Posit.Model format)) :
    exactProducts? pairs = pairs.mapM fun pair => do
      return (← pair.1.toRat?) * (← pair.2.toRat?) := by
  induction pairs with
  | nil => rfl
  | cons pair rest ih => simp [exactProducts?, ih, Option.bind_assoc]

/-- Fold exact product accumulation over a list of posit pairs. -/
@[inline] def foldMulAdd
    (accumulator : Model format)
    (pairs : List (FloatLib.Floats.Formats.Posit.Model format ×
      FloatLib.Floats.Formats.Posit.Model format)) : Model format :=
  pairs.foldl (fun quire pair => qMulAdd quire pair.1 pair.2) accumulator

/-- Fold exact posit accumulation over a list of posits. -/
@[inline] def foldAddP
    (accumulator : Model format)
    (addends : List (FloatLib.Floats.Formats.Posit.Model format)) : Model format :=
  addends.foldl qAddP accumulator

/-! ## Helpers -/

private theorem exists_toDyadic?_eq_some_of_toRat?_eq_some
    (value : FloatLib.Floats.Formats.Posit.Model format) (rational : Rat)
    (hvalue : value.toRat? = some rational) :
    ∃ dyadic : FloatLib.Numerics.Dyadic,
      value.toDyadic? = some dyadic ∧ dyadic.toRat = rational := by
  rwa [Posit.Model.toRat?_eq_toDyadic?_map, Option.map_eq_some_iff] at hvalue

private theorem toRat?_eq_some_iff (accumulator : Model format) (value : Rat) :
    accumulator.toRat? = some value ↔
      accumulator.isNaR = false ∧
        Rat.ofInt accumulator.coefficient * (2 : Rat) ^ scaleExponent format = value := by
  unfold toRat?
  by_cases hnar : accumulator.isNaR = true
  · simp [hnar]
  · simp [hnar]

/--
One more increment within the term bound keeps the coefficient within `consumed + 1` bounds, and
the sum stays ordinary while `consumed + 1` is below the term limit.
-/
private theorem natAbs_add_le_and_ordinary
    {accumulator increment : Int} {consumed limit bound : Nat}
    (haccumulator : accumulator.natAbs ≤ consumed * bound)
    (hincrement : increment.natAbs ≤ bound)
    (hconsumed : consumed + 1 < limit)
    (hbound : 0 < bound)
    (hlimit : limit * bound = 2 ^ (width format - 1)) :
    (accumulator + increment).natAbs ≤ (consumed + 1) * bound ∧
      OrdinaryCoefficient format (accumulator + increment) := by
  have hsum : (accumulator + increment).natAbs ≤ (consumed + 1) * bound :=
    calc
      _ ≤ accumulator.natAbs + increment.natAbs := Int.natAbs_add_le _ _
      _ ≤ consumed * bound + bound := Nat.add_le_add haccumulator hincrement
      _ = (consumed + 1) * bound := by rw [add_mul]; ac_rfl
  exact ⟨hsum, ordinaryCoefficient_of_natAbs_le_mul hsum hconsumed hbound hlimit⟩

/-- Folding steps that add the decoded terms gives the initial value plus their sum, provided
the bound on each increment and the strict term limit keep every coefficient ordinary. -/
private theorem toRat?_foldl_of_terms {α : Type*}
    (step : Model format → α → Model format) {decode : α → Option Rat} {limit bound : Nat}
    (hbound : 0 < bound) (hlimit : limit * bound = 2 ^ (width format - 1))
    (hstep : ∀ term decoded, decode term = some decoded → ∃ increment : Int,
      increment.natAbs ≤ bound ∧ ∀ acc : Model format,
        OrdinaryCoefficient format acc.coefficient →
        OrdinaryCoefficient format (acc.coefficient + increment) →
        (step acc term).coefficient = acc.coefficient + increment ∧
          (step acc term).toRat? =
            some (Rat.ofInt acc.coefficient * (2 : Rat) ^ scaleExponent format + decoded))
    {input : List α} {terms : List Rat}
    (hterms : List.Forall₂ (fun item value => decode item = some value) input terms)
    (acc : Model format) (value : Rat) (consumed : Nat) (hacc : acc.toRat? = some value)
    (hcoeff : acc.coefficient.natAbs ≤ consumed * bound) (hlen : consumed + input.length < limit) :
    (input.foldl step acc).toRat? = some (value + terms.sum) := by
  induction hterms generalizing acc value consumed with
  | nil => simpa using hacc
  | @cons term decoded rest _ hterm _ ih =>
    obtain ⟨increment, hinc, hnext⟩ := hstep term decoded hterm
    obtain ⟨hnar, rfl⟩ := (toRat?_eq_some_iff acc value).mp hacc
    have hrest : consumed + 1 + rest.length < limit := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen
    obtain ⟨hsize, hordinary⟩ := natAbs_add_le_and_ordinary (format := format)
      hcoeff hinc (by omega) hbound hlimit
    obtain ⟨hstore, hvalue⟩ := hnext acc ((ordinaryCoefficient_iff_isNaR_eq_false acc).mpr hnar)
      hordinary
    simpa only [List.foldl_cons, List.sum_cons, ← add_assoc] using
      ih (step acc term) _ (consumed + 1) hvalue (hstore ▸ hsize) hrest

/-! ## Fused product accumulation -/

/--
Loop invariant for exact product accumulation.

Suppose the accumulator denotes `value` and its coefficient magnitude is bounded by `consumed`
product bounds. If `consumed + pairs.length` is below the product limit, folding `pairs` gives a
quire that denotes `value` plus the exact sum of the products.
-/
theorem toRat?_foldMulAdd
    (pairs : List (FloatLib.Floats.Formats.Posit.Model format ×
      FloatLib.Floats.Formats.Posit.Model format))
    (products : List Rat)
    (hproducts : exactProducts? pairs = some products)
    (accumulator : Model format) (value : Rat) (consumed : Nat)
    (haccumulator : accumulator.toRat? = some value)
    (hcoefficient :
      accumulator.coefficient.natAbs ≤ consumed * productCoefficientBound format)
    (hlength : consumed + pairs.length < productSumTermLimit) :
    (foldMulAdd accumulator pairs).toRat? = some (value + products.sum) := by
  rw [exactProducts?_eq_mapM, List.mapM_eq_some_iff_forall₂] at hproducts
  refine toRat?_foldl_of_terms (fun acc pair => qMulAdd acc pair.1 pair.2) (Nat.two_pow_pos _)
    (productSumTermLimit_mul_productCoefficientBound format) ?_ hproducts accumulator value
    consumed haccumulator hcoefficient hlength
  intro pair decoded hpair
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    at hpair
  obtain ⟨leftRat, hleft, rightRat, hright, rfl⟩ := hpair
  obtain ⟨left, hl, rfl⟩ := exists_toDyadic?_eq_some_of_toRat?_eq_some pair.1 leftRat hleft
  obtain ⟨right, hr, rfl⟩ := exists_toDyadic?_eq_some_of_toRat?_eq_some pair.2 rightRat hright
  refine ⟨_, natAbs_coefficientOfDyadic_mul_le_productCoefficientBound
    pair.1 pair.2 left right hl hr, fun acc hacc hsum => ?_⟩
  exact ⟨coefficient_qMulAdd_of_ordinary acc pair.1 pair.2 left right hl hr hacc hsum,
    toRat?_qMulAdd_of_ordinary acc pair.1 pair.2 left right hl hr hacc hsum⟩

/--
Fewer than `2^31` exact products of ordinary posits accumulate from the zero quire without loss.

`exactProducts? pairs = some products` says that no input is NaR and names the exact rational
products. The final quire is ordinary and denotes their sum, and no step rounds.
-/
theorem toRat?_foldMulAdd_zero
    (pairs : List (FloatLib.Floats.Formats.Posit.Model format ×
      FloatLib.Floats.Formats.Posit.Model format))
    (products : List Rat)
    (hproducts : exactProducts? pairs = some products)
    (hlength : pairs.length < productSumTermLimit) :
    (foldMulAdd (zero format) pairs).toRat? = some products.sum := by
  have hfold :=
    toRat?_foldMulAdd pairs products hproducts (zero format) 0 0 (toRat?_zero format)
      (by simp) (by simpa using hlength)
  simpa using hfold

/-- Below the product limit, accumulating ordinary products never produces quire NaR. -/
theorem isNaR_foldMulAdd_zero
    (pairs : List (FloatLib.Floats.Formats.Posit.Model format ×
      FloatLib.Floats.Formats.Posit.Model format))
    (products : List Rat)
    (hproducts : exactProducts? pairs = some products)
    (hlength : pairs.length < productSumTermLimit) :
    (foldMulAdd (zero format) pairs).isNaR = false :=
  ((toRat?_eq_some_iff _ _).mp (toRat?_foldMulAdd_zero pairs products hproducts hlength)).1

/-! ## Posit accumulation -/

/--
Loop invariant for exact posit accumulation.

Suppose the accumulator denotes `value` and its coefficient magnitude is bounded by `consumed`
posit bounds. If `consumed + addends.length` is below the addend limit, folding `addends` gives a
quire that denotes `value` plus the exact sum of the addends.
-/
theorem toRat?_foldAddP
    (addends : List (FloatLib.Floats.Formats.Posit.Model format))
    (values : List Rat)
    (hvalues : exactValues? addends = some values)
    (accumulator : Model format) (value : Rat) (consumed : Nat)
    (haccumulator : accumulator.toRat? = some value)
    (hcoefficient :
      accumulator.coefficient.natAbs ≤ consumed * positCoefficientBound format)
    (hlength : consumed + addends.length < positSumTermLimit format) :
    (foldAddP accumulator addends).toRat? = some (value + values.sum) := by
  rw [exactValues?_eq_mapM, List.mapM_eq_some_iff_forall₂] at hvalues
  refine toRat?_foldl_of_terms qAddP (Nat.two_pow_pos _)
    (positSumTermLimit_mul_positCoefficientBound format) ?_ hvalues accumulator value consumed
    haccumulator hcoefficient hlength
  intro addend decoded hdecoded
  obtain ⟨dyadic, hd, rfl⟩ := exists_toDyadic?_eq_some_of_toRat?_eq_some addend decoded hdecoded
  refine ⟨_, natAbs_coefficientOfDyadic_le_positCoefficientBound addend dyadic hd,
    fun acc hacc hsum => ?_⟩
  exact ⟨coefficient_qAddP_of_ordinary acc addend dyadic hd hacc hsum,
    toRat?_qAddP_of_ordinary acc addend dyadic hd hacc hsum⟩

/--
Fewer than `2^(23 + 4n)` ordinary posits accumulate from the zero quire without loss.

`exactValues? addends = some values` says that no input is NaR and names the exact rational
addends. The final quire is ordinary and denotes their sum.
-/
theorem toRat?_foldAddP_zero
    (addends : List (FloatLib.Floats.Formats.Posit.Model format))
    (values : List Rat)
    (hvalues : exactValues? addends = some values)
    (hlength : addends.length < positSumTermLimit format) :
    (foldAddP (zero format) addends).toRat? = some values.sum := by
  have hfold :=
    toRat?_foldAddP addends values hvalues (zero format) 0 0 (toRat?_zero format)
      (by simp) (by simpa using hlength)
  simpa using hfold

/-- Below the addend limit, accumulating ordinary posits never produces quire NaR. -/
theorem isNaR_foldAddP_zero
    (addends : List (FloatLib.Floats.Formats.Posit.Model format))
    (values : List Rat)
    (hvalues : exactValues? addends = some values)
    (hlength : addends.length < positSumTermLimit format) :
    (foldAddP (zero format) addends).isNaR = false :=
  ((toRat?_eq_some_iff _ _).mp (toRat?_foldAddP_zero addends values hvalues hlength)).1

end FloatLib.Floats.Formats.Posit.Quire.Model
