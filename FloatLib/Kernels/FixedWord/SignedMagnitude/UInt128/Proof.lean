/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Kernels.FixedWord.Difference.Proof
public import FloatLib.Kernels.FixedWord.Product.Proof
public import FloatLib.Kernels.FixedWord.SignedMagnitude.Runtime
public import FloatLib.Numerics.Exact.Dyadic.Arithmetic.Proof -- shake: keep (public reexport)

/-!
# Exactness of two-limb signed-magnitude arithmetic

We refine two-limb signed-magnitude addition to exact dyadic arithmetic through `UInt128`. The proof
factors execution through a signed integer coefficient, so carrier arithmetic and exact-dyadic
semantics meet at one small boundary that doesn't depend on the representation.
-/

@[expose] public section

namespace FloatLib.Numerics.FixedWord

/-- Convert a sign and natural magnitude into its signed integer coefficient. -/
private def signedCoefficient (negative : Bool) (magnitude : Nat) : Int :=
  if negative then
    -Int.ofNat magnitude
  else
    Int.ofNat magnitude

/-- Build a common-exponent dyadic while canonicalizing exact cancellation. -/
private def canonicalScaledInt (coefficient : Int) (exponent : Int) : Dyadic :=
  if coefficient == 0 then
    Dyadic.zero
  else
    Dyadic.ofScaledInt coefficient exponent

/--
Interpret a two-limb signed magnitude as the canonical exact dyadic used after addition.

Exact cancellation is normalized to positive zero with exponent zero. Nonzero results retain the
common exponent at which their magnitudes were combined.
-/
def signedMagnitudeDyadic128
    (negative : Bool) (magnitude : UInt128) (exponent : Int) : Dyadic :=
  let coefficient :=
    if negative then
      -Int.ofNat magnitude.toNat
    else
      Int.ofNat magnitude.toNat
  if coefficient == 0 then
    Dyadic.zero
  else
    Dyadic.ofScaledInt coefficient exponent

/-- A nonzero signed natural coefficient has its direct dyadic fields. -/
private theorem canonicalScaledInt_signedCoefficient_eq_of_ne_zero
    (negative : Bool) (magnitude : Nat) (exponent : Int)
    (hnonzero : magnitude ≠ 0) :
    canonicalScaledInt (signedCoefficient negative magnitude) exponent =
      {
        negative
        significand := magnitude
        exponent
      } := by
  have hcoefficient : signedCoefficient negative magnitude ≠ 0 :=
    (Dyadic.signedSignificand_eq_zero ⟨negative, magnitude, exponent⟩).not.mpr hnonzero
  simp only [canonicalScaledInt, beq_iff_eq, hcoefficient, ite_false]
  exact Dyadic.ofScaledInt_signedSignificand ⟨negative, magnitude, exponent⟩ hnonzero

/--
A nonzero two-limb signed magnitude has the direct dyadic fields expected by downstream
rounding. Keeping this interpretation theorem next to the representation prevents arithmetic
clients from depending on the integer encoding used internally.
-/
theorem signedMagnitudeDyadic128_eq_of_toNat_ne_zero
    (negative : Bool) (magnitude : UInt128) (exponent : Int)
    (hnonzero : magnitude.toNat ≠ 0) :
    signedMagnitudeDyadic128 negative magnitude exponent =
      {
        negative
        significand := magnitude.toNat
        exponent
      } := by
  change
    canonicalScaledInt
        (signedCoefficient negative magnitude.toNat) exponent =
      _
  exact canonicalScaledInt_signedCoefficient_eq_of_ne_zero
    negative magnitude.toNat exponent hnonzero

/-- Same-exponent dyadic addition is canonical signed-integer addition. -/
private theorem addFields_sameExponent_eq_canonicalScaledInt
    (leftNegative rightNegative : Bool)
    (leftMagnitude rightMagnitude : Nat) (exponent : Int)
    (hleft : leftMagnitude ≠ 0) (hright : rightMagnitude ≠ 0) :
    Dyadic.addFields
        leftNegative leftMagnitude exponent
        rightNegative rightMagnitude exponent =
      canonicalScaledInt
        (signedCoefficient leftNegative leftMagnitude +
          signedCoefficient rightNegative rightMagnitude)
        exponent := by
  cases leftNegative <;> cases rightNegative
  · have hpositive :
        0 < (leftMagnitude : Int) + rightMagnitude := by
      exact_mod_cast Nat.add_pos_left (Nat.pos_of_ne_zero hleft) rightMagnitude
    simp [Dyadic.addFields, canonicalScaledInt, signedCoefficient,
      Dyadic.ofScaledInt, hleft, hright, ne_of_gt hpositive,
      Int.not_lt.mpr hpositive.le]
  · simp only [Dyadic.addFields, beq_iff_eq, hleft, ↓reduceIte, hright, Std.le_refl,
    Bool.false_eq_true, Int.ofNat_eq_natCast, sub_self, Int.toNat_zero, Nat.shiftLeft_eq',
    Nat.shiftLeft_zero, Bool.and_true, add_neg_lt_iff_lt_add, zero_add, Nat.cast_lt,
    canonicalScaledInt, signedCoefficient, Dyadic.ofScaledInt]
    split <;> rfl
  · simp only [Dyadic.addFields, beq_iff_eq, hleft, ↓reduceIte, hright, Std.le_refl,
    Int.ofNat_eq_natCast, Bool.false_eq_true, sub_self, Int.toNat_zero, Nat.shiftLeft_eq',
    Nat.shiftLeft_zero, Bool.and_false, neg_add_lt_iff_lt_add, add_zero, Nat.cast_lt,
    canonicalScaledInt, signedCoefficient, Dyadic.ofScaledInt]
    split <;> rfl
  · have hnegative :
        -(leftMagnitude : Int) + -(rightMagnitude : Int) < 0 := by
      have hpositive : 0 < leftMagnitude + rightMagnitude :=
        Nat.add_pos_left (Nat.pos_of_ne_zero hleft) rightMagnitude
      omega
    simp [Dyadic.addFields, canonicalScaledInt, signedCoefficient,
      Dyadic.ofScaledInt, hleft, hright, ne_of_lt hnegative, hnegative]

/--
Opposite-sign two-limb addition subtracts the smaller magnitude from the larger and keeps the
sign of the larger operand, so it needs no capacity premise.
-/
private theorem addSignedMagnitudes128_signedCoefficient_of_opposite
    (negative : Bool) (leftMagnitude rightMagnitude : UInt128) :
    signedCoefficient
        (addSignedMagnitudes128
          negative (!negative) leftMagnitude rightMagnitude).1
        (addSignedMagnitudes128
          negative (!negative) leftMagnitude rightMagnitude).2.toNat =
      signedCoefficient negative leftMagnitude.toNat +
        signedCoefficient (!negative) rightMagnitude.toNat := by
  by_cases hequal : leftMagnitude = rightMagnitude
  · subst rightMagnitude
    cases negative <;>
      simp [addSignedMagnitudes128, signedCoefficient, UInt128.toNat]
  · by_cases hless :
        UInt128.less leftMagnitude rightMagnitude = true
    · have hnatLess : leftMagnitude.toNat < rightMagnitude.toNat :=
        (UInt128.less_eq_true_iff leftMagnitude rightMagnitude).mp hless
      have hsub :
          (UInt128.sub rightMagnitude leftMagnitude).toNat =
            rightMagnitude.toNat - leftMagnitude.toNat :=
        UInt128.sub_toNat rightMagnitude leftMagnitude hnatLess.le
      cases negative <;>
        simp only [signedCoefficient, addSignedMagnitudes128, Bool.not_false, beq_true,
          Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hequal, hless, hsub,
          Int.ofNat_eq_natCast, Bool.not_true, beq_false] <;>
        omega
    · have hnotLess : ¬leftMagnitude.toNat < rightMagnitude.toNat := by
        intro h
        exact hless
          ((UInt128.less_eq_true_iff leftMagnitude rightMagnitude).mpr h)
      have hnatNe : leftMagnitude.toNat ≠ rightMagnitude.toNat := by
        intro h
        exact hequal (UInt128.toNat_injective h)
      have hnatLess : rightMagnitude.toNat < leftMagnitude.toNat := by
        omega
      have hsub :
          (UInt128.sub leftMagnitude rightMagnitude).toNat =
            leftMagnitude.toNat - rightMagnitude.toNat :=
        UInt128.sub_toNat leftMagnitude rightMagnitude hnatLess.le
      cases negative <;>
        simp only [signedCoefficient, addSignedMagnitudes128, Bool.not_false, beq_true,
          Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hequal, hless, hsub,
          Int.ofNat_eq_natCast, Bool.not_true, beq_false] <;>
        omega

/--
The native two-limb operation returns the exact sum of its signed integer coefficients.

Only same-sign addition needs a capacity premise. Opposite-sign subtraction is bounded by the
larger input magnitude.
-/
private theorem addSignedMagnitudes128_signedCoefficient
    (leftNegative rightNegative : Bool)
    (leftMagnitude rightMagnitude : UInt128)
    (hsum :
      leftNegative = rightNegative →
        leftMagnitude.toNat + rightMagnitude.toNat < 2 ^ 128) :
    signedCoefficient
        (addSignedMagnitudes128
          leftNegative rightNegative leftMagnitude rightMagnitude).1
        (addSignedMagnitudes128
          leftNegative rightNegative leftMagnitude rightMagnitude).2.toNat =
      signedCoefficient leftNegative leftMagnitude.toNat +
        signedCoefficient rightNegative rightMagnitude.toNat := by
  cases leftNegative <;> cases rightNegative
  · have hadd :=
      add128_value_toNat_of_lt
        leftMagnitude rightMagnitude (hsum rfl)
    simp [addSignedMagnitudes128, signedCoefficient, hadd]
  · exact addSignedMagnitudes128_signedCoefficient_of_opposite
      false leftMagnitude rightMagnitude
  · exact addSignedMagnitudes128_signedCoefficient_of_opposite
      true leftMagnitude rightMagnitude
  · have hadd :=
      add128_value_toNat_of_lt
        leftMagnitude rightMagnitude (hsum rfl)
    simp [addSignedMagnitudes128, signedCoefficient, hadd, add_comm]

/--
Two-limb signed-magnitude addition denotes exact dyadic addition at a common exponent.

The hypotheses are stated on the mathematical carrier view, so no caller needs
representation-specific zero lemmas.
-/
theorem signedMagnitudeDyadic128_addSignedMagnitudes128_eq_addFields
    (leftNegative rightNegative : Bool)
    (leftMagnitude rightMagnitude : UInt128) (exponent : Int)
    (hleft : leftMagnitude.toNat ≠ 0)
    (hright : rightMagnitude.toNat ≠ 0)
    (hsum :
      leftNegative = rightNegative →
        leftMagnitude.toNat + rightMagnitude.toNat < 2 ^ 128) :
    signedMagnitudeDyadic128
        (addSignedMagnitudes128
          leftNegative rightNegative leftMagnitude rightMagnitude).1
        (addSignedMagnitudes128
          leftNegative rightNegative leftMagnitude rightMagnitude).2
        exponent =
      Dyadic.addFields
        leftNegative leftMagnitude.toNat exponent
        rightNegative rightMagnitude.toNat exponent := by
  change
    canonicalScaledInt
        (signedCoefficient
          (addSignedMagnitudes128
            leftNegative rightNegative leftMagnitude rightMagnitude).1
          (addSignedMagnitudes128
            leftNegative rightNegative leftMagnitude rightMagnitude).2.toNat)
        exponent =
      _
  rw [addSignedMagnitudes128_signedCoefficient
    leftNegative rightNegative leftMagnitude rightMagnitude hsum]
  exact
    (addFields_sameExponent_eq_canonicalScaledInt
      leftNegative rightNegative
      leftMagnitude.toNat rightMagnitude.toNat exponent
      hleft hright).symm

end FloatLib.Numerics.FixedWord
