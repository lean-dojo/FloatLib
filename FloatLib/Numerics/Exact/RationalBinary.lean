/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Exact.Dyadic.Basic
public import FloatLib.Numerics.Kernel.Log2

public import Mathlib.Tactic.TypeStar

/-!
# Exact rational scaling by powers of two

Binary formats keep needing the same few exact operations. They locate a positive rational between
consecutive powers of two, move a binary exponent into a numerator or a denominator, and compare a
signed rational with a dyadic without constructing an enormous shifted integer.

We put these operations in the exact numerical layer and in no particular floating-point format, so
IEEE interchange, P3109, posits, and application-defined binary quantizers can share them without
importing one another's encoding or exceptional-value policy.
-/

@[expose] public section

namespace FloatLib.Numerics
namespace RationalBinary

/-- Reducing a quotient divides both magnitudes by one positive natural factor. -/
theorem exists_pos_factor_num_den (n : ℤ) (d : ℕ) (hd : d ≠ 0) :
    ∃ g : ℕ, 0 < g ∧ n.natAbs = ((n : ℚ) / d).num.natAbs * g ∧ d = ((n : ℚ) / d).den * g := by
  obtain ⟨c, hnum, hden⟩ : ∃ c : ℤ, n = c * ((n : ℚ) / d).num ∧
      (d : ℤ) = c * ((n : ℚ) / d).den := by
    exact mod_cast @Rat.exists_eq_mul_div_num_and_eq_mul_div_den n d (Int.natCast_ne_zero.mpr hd)
  have hden' : d = ((n : ℚ) / d).den * c.natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm c.natAbs] using
      congrArg Int.natAbs hden
  refine ⟨c.natAbs, Nat.pos_of_ne_zero (fun h => hd (by simpa [h] using hden')), ?_, hden'⟩
  simpa only [Int.natAbs_mul, Nat.mul_comm c.natAbs] using congrArg Int.natAbs hnum

/-- Test `numerator / denominator < 2^exponent` for a positive denominator, using integers. -/
@[inline] def lessThanPowerOfTwo
    (numerator denominator : Nat) (exponent : Int) : Bool :=
  match exponent with
  | .ofNat shift => numerator < Nat.shiftLeft denominator shift
  | .negSucc shift => Nat.shiftLeft numerator (shift + 1) < denominator

/-- Nonnegative exponents shift the denominator in the strict comparison. -/
@[simp, grind =] theorem lessThanPowerOfTwo_ofNat
    (numerator denominator shift : Nat) :
    lessThanPowerOfTwo numerator denominator (Int.ofNat shift) =
      decide (numerator < Nat.shiftLeft denominator shift) :=
  rfl

/-- A natural exponent shifts the denominator in the strict comparison. -/
@[simp, grind =] theorem lessThanPowerOfTwo_natCast
    (numerator denominator shift : Nat) :
    lessThanPowerOfTwo numerator denominator (shift : Int) =
      decide (numerator < Nat.shiftLeft denominator shift) :=
  rfl

/-- Negative exponents shift the numerator in the strict comparison. -/
@[simp, grind =] theorem lessThanPowerOfTwo_negSucc
    (numerator denominator shift : Nat) :
    lessThanPowerOfTwo numerator denominator (Int.negSucc shift) =
      decide (Nat.shiftLeft numerator (shift + 1) < denominator) :=
  rfl

/-- Test `numerator / denominator ≥ 2^exponent` for a positive denominator, using integers. -/
@[inline] def atLeastPowerOfTwo
    (numerator denominator : Nat) (exponent : Int) : Bool :=
  match exponent with
  | .ofNat shift => numerator ≥ Nat.shiftLeft denominator shift
  | .negSucc shift => Nat.shiftLeft numerator (shift + 1) ≥ denominator

/-- Nonnegative exponents shift the denominator in the non-strict comparison. -/
@[simp, grind =] theorem atLeastPowerOfTwo_ofNat
    (numerator denominator shift : Nat) :
    atLeastPowerOfTwo numerator denominator (Int.ofNat shift) =
      decide (numerator ≥ Nat.shiftLeft denominator shift) :=
  rfl

/-- A natural exponent shifts the denominator in the non-strict comparison. -/
@[simp, grind =] theorem atLeastPowerOfTwo_natCast
    (numerator denominator shift : Nat) :
    atLeastPowerOfTwo numerator denominator (shift : Int) =
      decide (numerator ≥ Nat.shiftLeft denominator shift) :=
  rfl

/-- Negative exponents shift the numerator in the non-strict comparison. -/
@[simp, grind =] theorem atLeastPowerOfTwo_negSucc
    (numerator denominator shift : Nat) :
    atLeastPowerOfTwo numerator denominator (Int.negSucc shift) =
      decide (Nat.shiftLeft numerator (shift + 1) ≥ denominator) :=
  rfl

/-- Subtract two natural readings in `Int`. With `leading = Nat.log2` on positive inputs,
this is the difference between their highest set-bit positions. -/
abbrev leadingBitDifference (leading : Nat → Nat) (numerator denominator : Nat) : Int :=
  Int.ofNat (leading numerator) - Int.ofNat (leading denominator)

/--
Compute `⌊log₂(numerator / denominator)⌋`.

It is meant for a positive numerator and denominator. We keep the kernel total because that's
convenient inside executable quantizers, and proofs establish the preconditions where logarithmic
bounds are used.

The first estimate is the difference of the positions of the two leading bits. They are read by
`Kernel.log2`, which Lean's kernel evaluates in a few native operations where `Nat.log2` takes
one step for each bit, and which compiled code runs as `Nat.log2`; `floorLog2_eq_log2` is the
definition with `Nat.log2`.
-/
@[inline] def floorLog2 (numerator denominator : Nat) : Int :=
  let initial := dsimp% only [leadingBitDifference]
    leadingBitDifference Kernel.log2 numerator denominator
  let lower :=
    if lessThanPowerOfTwo numerator denominator initial then
      initial - 1
    else
      initial
  if atLeastPowerOfTwo numerator denominator (lower + 1) then
    lower + 1
  else
    lower

/-- `floorLog2` with the leading bits read by `Nat.log2`: the form that proofs unfold. -/
theorem floorLog2_eq_log2 (numerator denominator : Nat) :
    floorLog2 numerator denominator =
      (let initial := dsimp% only [leadingBitDifference]
          leadingBitDifference Nat.log2 numerator denominator
      let lower :=
        if lessThanPowerOfTwo numerator denominator initial then
          initial - 1
        else
          initial
      if atLeastPowerOfTwo numerator denominator (lower + 1) then
        lower + 1
      else
        lower) := by
  simp only [floorLog2, Kernel.log2_eq]

/--
Represent `(numerator / denominator) * 2^exponent` as a ratio of natural numbers.

Positive exponents shift the numerator and negative exponents shift the denominator. No division
or approximation occurs.
-/
@[inline] def scaleByPowerOfTwo
    (numerator denominator : Nat) : Int → Nat × Nat
  | .ofNat shift => (Nat.shiftLeft numerator shift, denominator)
  | .negSucc shift =>
      (numerator, Nat.shiftLeft denominator (shift + 1))

/-- Apply an observation to the exact pair of naturals produced by binary scaling. -/
abbrev applyScaled {α : Sort*} (observe : Nat → Nat → α) (numerator denominator : Nat)
    (exponent : Int) : α :=
  let scaled := scaleByPowerOfTwo numerator denominator exponent
  observe scaled.1 scaled.2

/-- Scaling by a nonnegative exponent shifts only the numerator. -/
@[simp, grind =] theorem scaleByPowerOfTwo_ofNat
    (numerator denominator shift : Nat) :
    scaleByPowerOfTwo numerator denominator (Int.ofNat shift) =
      (Nat.shiftLeft numerator shift, denominator) :=
  rfl

/-- Scaling by a natural exponent shifts only the numerator. -/
@[simp, grind =] theorem scaleByPowerOfTwo_natCast
    (numerator denominator shift : Nat) :
    scaleByPowerOfTwo numerator denominator (shift : Int) =
      (Nat.shiftLeft numerator shift, denominator) :=
  rfl

/-- Scaling by `2^0` leaves both sides of the exact quotient unchanged. -/
@[simp, grind =] theorem scaleByPowerOfTwo_zero
    (numerator denominator : Nat) :
    scaleByPowerOfTwo numerator denominator 0 =
      (numerator, denominator) := by
  simp [scaleByPowerOfTwo]

/-- Scaling by a negative exponent shifts only the denominator. -/
@[simp, grind =] theorem scaleByPowerOfTwo_negSucc
    (numerator denominator shift : Nat) :
    scaleByPowerOfTwo numerator denominator (Int.negSucc shift) =
      (numerator, Nat.shiftLeft denominator (shift + 1)) :=
  rfl

/--
Scaling shifts the numerator by the positive part of the exponent and the denominator by its
negative part, for every exponent.
-/
theorem scaleByPowerOfTwo_eq_shifts (numerator denominator : Nat) (exponent : Int) :
    scaleByPowerOfTwo numerator denominator exponent =
      (numerator <<< exponent.toNat, denominator <<< (-exponent).toNat) := by
  cases exponent with
  | ofNat shift =>
      have hnegative : (-Int.ofNat shift).toNat = 0 := by
        cases shift <;> rfl
      rw [hnegative]
      rfl
  | negSucc shift => rfl

/-- Shifting the natural pair multiplies its quotient by `2 ^ exponent` in any semifield. -/
theorem div_scaleByPowerOfTwo {K : Type*} [Semifield K] (numerator denominator : ℕ) (exponent : ℤ) :
    ((scaleByPowerOfTwo numerator denominator exponent).1 : K) /
        (scaleByPowerOfTwo numerator denominator exponent).2 =
      (numerator : K) / denominator * (2 : K) ^ exponent := by
  cases exponent with
  | ofNat shift =>
    simp [scaleByPowerOfTwo, Nat.shiftLeft_eq', Nat.shiftLeft_eq, div_mul_eq_mul_div]
  | negSucc shift =>
    simp [scaleByPowerOfTwo, Nat.shiftLeft_eq', Nat.shiftLeft_eq, zpow_negSucc,
      div_mul_eq_div_mul_one_div]

/-- A nonzero numerator remains nonzero after exact binary scaling. -/
theorem scaleByPowerOfTwo_fst_ne_zero
    (numerator denominator : Nat) (exponent : Int)
    (hnumerator : numerator ≠ 0) :
    (scaleByPowerOfTwo numerator denominator exponent).1 ≠ 0 := by
  cases exponent with
  | ofNat shift =>
      simp only [scaleByPowerOfTwo_ofNat]
      exact mt Nat.shiftLeft_eq_zero_iff.mp hnumerator
  | negSucc shift =>
      simpa using hnumerator

/-- A nonzero denominator remains nonzero after exact binary scaling. -/
theorem scaleByPowerOfTwo_snd_ne_zero
    (numerator denominator : Nat) (exponent : Int)
    (hdenominator : denominator ≠ 0) :
    (scaleByPowerOfTwo numerator denominator exponent).2 ≠ 0 := by
  cases exponent with
  | ofNat shift =>
      simpa using hdenominator
  | negSucc shift =>
      simp only [scaleByPowerOfTwo_negSucc]
      exact mt Nat.shiftLeft_eq_zero_iff.mp hdenominator

/--
Compare `(numerator / denominator) * 2^exponent`, with the supplied sign, against a dyadic.

A zero denominator returns `none`. After multiplying the denominator by the dyadic significand, a
leading-position test often decides the result. Only equal leading positions need exponent
alignment, and that shift is then bounded by the integer operand widths.
-/
def compareDyadicScaled? (negative : Bool) (numerator denominator : Nat)
    (exponent : Int) (value : Dyadic) : Option Ordering :=
  if denominator == 0 then
    none
  else if numerator == 0 then
    if value.significand == 0 then some .eq
    else if value.negative then some .gt else some .lt
  else if value.significand == 0 then
    if negative then some .lt else some .gt
  else if negative != value.negative then
    if negative then some .lt else some .gt
  else
    let relativeExponent := exponent - value.exponent
    let scaledDenominator := denominator * value.significand
    let leadingExponent :=
      floorLog2 numerator scaledDenominator + relativeExponent
    let magnitudeOrder :=
      if leadingExponent < 0 then
        .lt
      else if leadingExponent > 0 then
        .gt
      else
        let scaled :=
          scaleByPowerOfTwo numerator scaledDenominator relativeExponent
        compare scaled.1 scaled.2
    some (if negative then magnitudeOrder.swap else magnitudeOrder)

/-- Compare an exact signed rational with a dyadic. -/
def compareDyadic? (negative : Bool) (numerator denominator : Nat)
    (value : Dyadic) : Option Ordering :=
  compareDyadicScaled? negative numerator denominator 0 value

end RationalBinary
end FloatLib.Numerics
