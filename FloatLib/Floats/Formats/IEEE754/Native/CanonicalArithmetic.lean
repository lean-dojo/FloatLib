module

public import FloatLib.Floats.Formats.IEEE754.Native.Extrema
public import FloatLib.Floats.Formats.IEEE754.Native.Fma
public import FloatLib.Floats.Formats.IEEE754.Native.MulDiv
public import FloatLib.Floats.Formats.IEEE754.Native.Sqrt

import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation
import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.NonNaN

/-!
# Arithmetic on Lean's packed model

For an IEEE descriptor, nearest-even addition, subtraction, multiplication, division, square root
and fused multiply-add agree with Lean's model after canonicalizing FloatLib's result word.
Canonicalization preserves signed zeros and infinities but discards NaN signs and payloads.
The square-root equation is `canonicalizeModel_sqrt_eq_model` from `Native.Sqrt`. On canonical
operands, all but subtraction also agree bit for bit before canonicalization. Subtraction agrees
bit for bit when the left word is canonical and the right is not a NaN
(`sub_eq_ofModel_sub_of_not_isNaN_right`). Subtracting a canonical NaN from a finite operand can
produce a NaN with the opposite sign.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model

open Float.Model (UnpackedFloat)
open Float.Model.UnpackedFloat

variable {fmt : FloatFormat}

private theorem signBit_toModel_cases (x : Model fmt) :
    match toModel x with
    | .notANumber => True
    | .infinity sign | .zero sign | .finite sign .. => signBit x = modelSignBit sign := by
  unfold toModel unpack
  dsimp only
  split_ifs <;> first | trivial | exact (modelSignBit_ofBitVec_unpackSign x).symm

private theorem isZero_eq_unpacked (hfmt : fmt.isIEEE = true) (x : Model fmt) :
    isZero x = (match toModel x with | .zero _ => true | _ => false) := by
  cases hzero : isZero x
  · cases hx : toModel x <;> try rfl
    rename_i sign
    have hd : toDyadic? x = some ⟨modelSignBit sign, 0, 0⟩ := by
      rw [toDyadic?_ieee_eq_model fmt hfmt, hx]
      rfl
    rw [isZero_eq_true_of_toDyadic?_some_of_mant_eq_zero hd rfl] at hzero
    contradiction
  · rw [toModel_of_isZero hfmt x hzero]

private theorem canonicalizeModel_invalidResult (hfmt : fmt.isIEEE = true) :
    canonicalizeModel (invalidResult fmt) = ofModel fmt .notANumber := by
  rw [invalidResult_eq_ofModel_notANumber hfmt, canonicalizeModel_ofModel]

private theorem canonicalizeModel_binary (hfmt : fmt.isIEEE = true) (x y result : Model fmt)
    (op : UnpackedFloat → UnpackedFloat → UnpackedFloat)
    (left : ∀ value, op .notANumber value = .notANumber)
    (right : ∀ value, op value .notANumber = .notANumber)
    (nan : isNaN x = true ∨ isNaN y = true → isNaN result = true)
    (finite : (toModel x).isFinite = true → (toModel y).isFinite = true →
      result = ofModel fmt (op (toModel x) (toModel y)))
    (special : chooseNaN2 x y = none → (toModel x).isNaN = false → (toModel y).isNaN = false →
      ¬ ((toModel x).isFinite = true ∧ (toModel y).isFinite = true) →
      canonicalizeModel result = ofModel fmt (op (toModel x) (toModel y))) :
    canonicalizeModel result = ofModel fmt (op (toModel x) (toModel y)) := by
  by_cases hnan : isNaN x = true ∨ isNaN y = true
  · rw [canonicalizeModel, toModel_of_isNaN hfmt result (nan hnan)]
    rcases hnan with hx | hy
    · rw [toModel_of_isNaN hfmt x hx, left]
    · rw [toModel_of_isNaN hfmt y hy, right]
  by_cases hfinite : (toModel x).isFinite = true ∧ (toModel y).isFinite = true
  · rw [finite hfinite.1 hfinite.2, canonicalizeModel_ofModel]
  have hnn : isNaN x = false ∧ isNaN y = false := by simpa using hnan
  exact special ((chooseNaN2_eq_none_iff x y).2 hnn)
    ((isNaN_toModel hfmt x).trans hnn.1) ((isNaN_toModel hfmt y).trans hnn.2) hfinite

/-- Nearest-even addition agrees with Lean after canonicalizing the result word. -/
theorem canonicalizeModel_add_eq_model (hfmt : fmt.isIEEE = true) (x y : Model fmt) :
    canonicalizeModel (add x y) =
      ofModel fmt (UnpackedFloat.add fmt.toModel (toModel x) (toModel y)) := by
  apply canonicalizeModel_binary hfmt x y _ _ (fun _ => rfl) (fun value => by cases value <;> rfl)
    (fun h => isNaN_add_of_isNaN h) (add_eq_ofModel_add_of_isFinite hfmt x y)
  intro hchoose hnx hny hfinite
  have hsx := signBit_toModel_cases x
  have hsy := signBit_toModel_cases y
  rw [Proof.add_eq_spec, Spec.add, toDyadic?_ieee_eq_model fmt hfmt x,
    toDyadic?_ieee_eq_model fmt hfmt y, hchoose, ← isInf_toModel hfmt x, ← isInf_toModel hfmt y]
  cases hx : toModel x <;> cases hy : toModel y <;>
    simp_all only [UnpackedFloat.isNaN, UnpackedFloat.isFinite, Bool.false_eq_true,
      Bool.true_eq_false, and_false, false_and, and_self, not_true_eq_false, not_false_eq_true,
      UnpackedFloat.isInf, unpackedToDyadic?, UnpackedFloat.add, ite_true, ite_false]
  case infinity.infinity left right =>
    cases left <;> cases right <;> first
      | exact canonicalizeModel_invalidResult hfmt
      | exact congrArg (ofModel fmt) hx
  all_goals simp only [canonicalizeModel, hx, hy]

/-- Subtraction agrees after canonicalization, including when the right operand is a NaN. -/
theorem canonicalizeModel_sub_eq_model (hfmt : fmt.isIEEE = true) (x y : Model fmt) :
    canonicalizeModel (sub x y) =
      ofModel fmt (UnpackedFloat.sub fmt.toModel (toModel x) (toModel y)) := by
  rw [Proof.sub_eq_spec, Spec.sub, ← Proof.add_eq_spec, canonicalizeModel_add_eq_model hfmt,
    toModel_neg hfmt, unpacked_sub_eq_add_neg]

/-- Nearest-even multiplication agrees after canonicalization, with no finiteness premise. -/
theorem canonicalizeModel_mul_eq_model (hfmt : fmt.isIEEE = true) (x y : Model fmt) :
    canonicalizeModel (mul x y) =
      ofModel fmt (UnpackedFloat.mul fmt.toModel (toModel x) (toModel y)) := by
  apply canonicalizeModel_binary hfmt x y _ _ (fun _ => rfl) (fun value => by cases value <;> rfl)
    (fun h => isNaN_mul_of_isNaN h) (mul_eq_ofModel_mul_of_isFinite hfmt x y)
  intro hchoose hnx hny hfinite
  have hsx := signBit_toModel_cases x
  have hsy := signBit_toModel_cases y
  rw [Proof.mul_eq_spec, Spec.mul, toDyadic?_ieee_eq_model fmt hfmt x,
    toDyadic?_ieee_eq_model fmt hfmt y, hchoose, ← isInf_toModel hfmt x, ← isInf_toModel hfmt y,
    isZero_eq_unpacked hfmt x, isZero_eq_unpacked hfmt y]
  cases hx : toModel x <;> cases hy : toModel y <;>
    simp_all only [UnpackedFloat.isNaN, UnpackedFloat.isFinite, UnpackedFloat.isInf,
      Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, not_true_eq_false,
      not_false_eq_true, unpackedToDyadic?, UnpackedFloat.mul, ite_true, ite_false,
      canonicalizeModel_invalidResult hfmt, nativeOverflow_eq_ofModel_infinity hfmt,
      canonicalizeModel_ofModel, modelSign_xor_eq_mul]

/-- Nearest-even division agrees after canonicalization, including zeros and infinities. -/
theorem canonicalizeModel_div_eq_model (hfmt : fmt.isIEEE = true) (x y : Model fmt) :
    canonicalizeModel (div x y) =
      ofModel fmt (UnpackedFloat.div fmt.toModel (toModel x) (toModel y)) := by
  apply canonicalizeModel_binary hfmt x y _ _ (fun _ => rfl) (fun value => by cases value <;> rfl)
    (fun h => isNaN_div_of_isNaN h) (div_eq_ofModel_div_of_isFinite hfmt x y)
  intro hchoose hnx hny hfinite
  have hsx := signBit_toModel_cases x
  have hsy := signBit_toModel_cases y
  rw [Proof.div_eq_spec, Spec.div, toDyadic?_ieee_eq_model fmt hfmt x,
    toDyadic?_ieee_eq_model fmt hfmt y]
  simp only [Spec.divSpecial, hchoose, ← isInf_toModel hfmt x, ← isInf_toModel hfmt y]
  cases hx : toModel x <;> cases hy : toModel y <;>
    simp_all only [UnpackedFloat.isNaN, UnpackedFloat.isFinite, UnpackedFloat.isInf,
      Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, not_true_eq_false,
      not_false_eq_true, unpackedToDyadic?, UnpackedFloat.div, ite_true, ite_false,
      canonicalizeModel_invalidResult hfmt, nativeOverflow_eq_ofModel_infinity hfmt,
      zero_eq_ofModel_zero hfmt, canonicalizeModel_ofModel, modelSign_xor_eq_div]

private theorem canonicalizeModel_fma_infinities (hfmt : fmt.isIEEE = true)
    (left right addend : Sign) :
    canonicalizeModel (if modelSignBit addend != (modelSignBit left ^^ modelSignBit right) then
      invalidResult fmt else nativeOverflow fmt (modelSignBit left ^^ modelSignBit right)) =
      ofModel fmt (if left * right == addend then .infinity addend else .notANumber) := by
  cases left <;> cases right <;> cases addend <;> first
    | exact canonicalizeModel_invalidResult hfmt
    | exact (congrArg canonicalizeModel (nativeOverflow_eq_ofModel_infinity hfmt _)).trans
        (canonicalizeModel_ofModel fmt _)

/-- Nearest-even fused multiply-add agrees after canonicalization, including invalid products. -/
theorem canonicalizeModel_fma_eq_model (hfmt : fmt.isIEEE = true) (x y z : Model fmt) :
    canonicalizeModel (fma x y z) =
      ofModel fmt (UnpackedFloat.fma fmt.toModel (toModel x) (toModel y) (toModel z)) := by
  by_cases hfinite : (toModel x).isFinite = true ∧ (toModel y).isFinite = true ∧
      (toModel z).isFinite = true
  · rw [fma_eq_ofModel_fma_of_isFinite hfmt x y z hfinite.1 hfinite.2.1 hfinite.2.2,
      canonicalizeModel_ofModel]
  rw [Proof.fma_eq_spec, Spec.fma]
  cases hchoose : chooseNaN3 x y z with
  | some nan =>
    rw [canonicalizeModel, toModel_of_isNaN hfmt nan (isNaN_of_chooseNaN3_eq_some hchoose)]
    by_cases hx : isNaN x = true
    · rw [toModel_of_isNaN hfmt x hx]; rfl
    by_cases hy : isNaN y = true
    · rw [toModel_of_isNaN hfmt y hy]; cases toModel x <;> rfl
    by_cases hz : isNaN z = true
    · rw [toModel_of_isNaN hfmt z hz]; cases toModel x <;> cases toModel y <;> rfl
    have hnone := (chooseNaN3_eq_none_iff x y z).2
      ⟨by simpa using hx, by simpa using hy, by simpa using hz⟩
    simp [hchoose] at hnone
  | none =>
    obtain ⟨hnx, hny, hnz⟩ := (chooseNaN3_eq_none_iff x y z).1 hchoose
    rw [← isNaN_toModel hfmt] at hnx hny hnz
    have hsx := signBit_toModel_cases x
    have hsy := signBit_toModel_cases y
    have hsz := signBit_toModel_cases z
    rw [← isInf_toModel hfmt x, ← isInf_toModel hfmt y, ← isInf_toModel hfmt z,
      isZero_eq_unpacked hfmt x, isZero_eq_unpacked hfmt y]
    cases hx : toModel x <;> cases hy : toModel y <;> cases hz : toModel z <;>
      simp only [hx, hy, hz, UnpackedFloat.isNaN, UnpackedFloat.isFinite, Bool.true_eq_false,
        Bool.false_eq_true, and_self, not_true_eq_false] at hnx hny hnz hfinite hsx hsy hsz
    all_goals
      simp only [UnpackedFloat.isInf, UnpackedFloat.fma, Bool.or_true, Bool.true_or,
        Bool.false_or, Bool.false_eq_true, ite_true, ite_false]
      first
      | exact canonicalizeModel_invalidResult hfmt
      | exact congrArg (ofModel fmt) hz
      | rw [hsx, hsy, hsz]; exact canonicalizeModel_fma_infinities hfmt _ _ _
      | rw [hsx, hsy, nativeOverflow_eq_ofModel_infinity hfmt, canonicalizeModel_ofModel];
        exact congrArg (fun sign => ofModel fmt (.infinity sign)) (modelSign_xor_eq_mul _ _)

private theorem chooseNaN3_of_isModelCanonical (hfmt : fmt.isIEEE = true)
    {x y z nan : Model fmt} (hx : IsModelCanonical x) (hy : IsModelCanonical y)
    (hz : IsModelCanonical z) (h : chooseNaN3 x y z = some nan) : nan = canonicalNaN fmt := by
  unfold chooseNaN3 at h
  split_ifs at h <;> apply (Option.some.inj h).symm.trans <;>
    apply quietNaN_eq_canonicalNaN_of_isModelCanonical hfmt (by assumption) <;>
    first | assumption | exact isNaN_of_isSignaling (by assumption)

private theorem isModelCanonical_roundDyadic (hfmt : fmt.isIEEE = true) (value : Numerics.Dyadic) :
    IsModelCanonical (roundDyadic fmt value) :=
  isModelCanonical_of_isNaN_eq_false hfmt (isNaN_roundDyadic_eq_false fmt value hfmt)

private theorem isModelCanonical_chooseNaN2 (hfmt : fmt.isIEEE = true) {x y nan : Model fmt}
    (hx : IsModelCanonical x) (hy : IsModelCanonical y) (h : chooseNaN2 x y = some nan) :
    IsModelCanonical nan := by
  rw [eq_canonicalNaN_of_chooseNaN2_eq_some hfmt hx hy h, canonicalNaN_eq_ofModel_notANumber]
  exact isModelCanonical_ofModel fmt _

/-- For canonical input words, nearest-even addition agrees bit for bit with Lean's model. -/
theorem add_eq_ofModel_add (hfmt : fmt.isIEEE = true) {x y : Model fmt}
    (hx : IsModelCanonical x) (hy : IsModelCanonical y) :
    add x y =
      ofModel fmt (UnpackedFloat.add fmt.toModel (toModel x) (toModel y)) := by
  apply (eq_iff_isModelCanonical_of_canonicalizeModel_eq
    (canonicalizeModel_add_eq_model hfmt x y)).2
  rw [Proof.add_eq_spec, Spec.add]
  split
  · exact isModelCanonical_roundDyadic hfmt _
  · split
    · exact isModelCanonical_chooseNaN2 hfmt hx hy (by assumption)
    · split_ifs <;> first
      | assumption
      | rw [invalidResult_eq_ofModel_notANumber hfmt]; exact isModelCanonical_ofModel fmt _

/-- Nearest-even subtraction agrees bit for bit with Lean's model if the left word is canonical and
the right is not a NaN; neither operand needs to be finite. -/
theorem sub_eq_ofModel_sub_of_not_isNaN_right (hfmt : fmt.isIEEE = true) {x y : Model fmt}
    (hx : IsModelCanonical x) (hy : isNaN y = false) :
    sub x y = ofModel fmt (UnpackedFloat.sub fmt.toModel (toModel x) (toModel y)) := by
  have hneg := isModelCanonical_of_isNaN_eq_false hfmt ((isNaN_neg y).trans hy)
  rw [Proof.sub_eq_spec, Spec.sub, ← Proof.add_eq_spec, add_eq_ofModel_add hfmt hx hneg,
    toModel_neg hfmt, unpacked_sub_eq_add_neg]

/-- For canonical input words, nearest-even multiplication agrees bit for bit with Lean's model. -/
theorem mul_eq_ofModel_mul (hfmt : fmt.isIEEE = true) {x y : Model fmt}
    (hx : IsModelCanonical x) (hy : IsModelCanonical y) :
    mul x y =
      ofModel fmt (UnpackedFloat.mul fmt.toModel (toModel x) (toModel y)) := by
  apply (eq_iff_isModelCanonical_of_canonicalizeModel_eq
    (canonicalizeModel_mul_eq_model hfmt x y)).2
  rw [Proof.mul_eq_spec, Spec.mul]
  split
  · dsimp only
    split_ifs
    · rw [zero_eq_ofModel_zero hfmt]; exact isModelCanonical_ofModel fmt _
    · exact isModelCanonical_roundDyadic hfmt _
  · split
    · exact isModelCanonical_chooseNaN2 hfmt hx hy (by assumption)
    · split_ifs <;> simp only [invalidResult_eq_ofModel_notANumber hfmt,
        nativeOverflow_eq_ofModel_infinity hfmt, isModelCanonical_ofModel]

/-- For canonical input words, nearest-even division agrees bit for bit with Lean's model. -/
theorem div_eq_ofModel_div (hfmt : fmt.isIEEE = true) {x y : Model fmt}
    (hx : IsModelCanonical x) (hy : IsModelCanonical y) :
    div x y =
      ofModel fmt (UnpackedFloat.div fmt.toModel (toModel x) (toModel y)) := by
  apply (eq_iff_isModelCanonical_of_canonicalizeModel_eq
    (canonicalizeModel_div_eq_model hfmt x y)).2
  rw [Proof.div_eq_spec, Spec.div]
  split
  · dsimp only
    simp only [beq_iff_eq]
    split_ifs <;> try simp only [invalidResult_eq_ofModel_notANumber hfmt,
      nativeOverflow_eq_ofModel_infinity hfmt, zero_eq_ofModel_zero hfmt, isModelCanonical_ofModel]
    apply isModelCanonical_of_isNaN_eq_false hfmt
    exact isNaN_roundRatScaled_eq_false _ _ _ _ _ hfmt (by assumption)
  · rw [Spec.divSpecial]
    split
    · exact isModelCanonical_chooseNaN2 hfmt hx hy (by assumption)
    · split_ifs <;> simp only [invalidResult_eq_ofModel_notANumber hfmt,
        nativeOverflow_eq_ofModel_infinity hfmt, zero_eq_ofModel_zero hfmt,
        isModelCanonical_ofModel]

/-- On canonical inputs, nearest-even fused multiply-add agrees bit for bit with Lean's model. -/
theorem fma_eq_ofModel_fma (hfmt : fmt.isIEEE = true) {x y z : Model fmt}
    (hx : IsModelCanonical x) (hy : IsModelCanonical y) (hz : IsModelCanonical z) :
    fma x y z =
      ofModel fmt (UnpackedFloat.fma fmt.toModel (toModel x) (toModel y) (toModel z)) := by
  apply (eq_iff_isModelCanonical_of_canonicalizeModel_eq
    (canonicalizeModel_fma_eq_model hfmt x y z)).2
  rw [Proof.fma_eq_spec, Spec.fma]
  cases hchoose : chooseNaN3 x y z with
  | some nan =>
    rw [chooseNaN3_of_isModelCanonical hfmt hx hy hz hchoose, canonicalNaN_eq_ofModel_notANumber]
    exact isModelCanonical_ofModel fmt _
  | none =>
    dsimp only
    split_ifs <;> simp only [invalidResult_eq_ofModel_notANumber hfmt,
      nativeOverflow_eq_ofModel_infinity hfmt, isModelCanonical_ofModel, hz]
    split
    · exact isModelCanonical_roundDyadic hfmt _
    · exact isModelCanonical_ofModel fmt _

/-- For a canonical input word, nearest-even square root agrees bit for bit with Lean's model. -/
theorem sqrt_eq_ofModel_sqrt (hfmt : fmt.isIEEE = true) {x : Model fmt}
    (hx : IsModelCanonical x) :
    sqrt x = ofModel fmt (UnpackedFloat.sqrt fmt.toModel (toModel x)) := by
  apply (eq_iff_isModelCanonical_of_canonicalizeModel_eq
    (canonicalizeModel_sqrt_eq_model hfmt x)).2
  rw [Proof.sqrt_eq_spec]
  cases hnan : isNaN x with
  | true => simp [Spec.sqrt, chooseNaN1, hnan,
      quietNaN_eq_canonicalNaN_of_isModelCanonical hfmt hx hnan, canonicalNaN_eq_ofModel_notANumber,
      isModelCanonical_ofModel]
  | false =>
    cases hinf : isInfinite x with
    | true => cases hsign : signBit x <;> simp [Spec.sqrt, chooseNaN1, hnan, hinf, hsign,
          invalidResult_eq_ofModel_notANumber hfmt, nativeOverflow_eq_ofModel_infinity hfmt,
          isModelCanonical_ofModel]
    | false =>
      cases hzero : isZero x with
      | true => simpa [Spec.sqrt, chooseNaN1, hnan, hinf, hzero] using hx
      | false =>
        cases hsign : signBit x with
        | true => simp [Spec.sqrt, chooseNaN1, hnan, hinf, hzero, hsign,
            invalidResult_eq_ofModel_notANumber hfmt, isModelCanonical_ofModel]
        | false =>
          rw [Spec.sqrt_eq_model hfmt x
            (isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false x hnan hinf) hsign]
          exact isModelCanonical_ofModel fmt _

end FloatLib.Floats.Formats.BinaryInterchange.Model
