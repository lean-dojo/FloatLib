/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.IncompleteGammaThrough

/-!
# The incomplete gamma functions of E4M3 and E5M2, through binary32, on a block of pairs

`igamma` and `igammac` take two arguments, so an 8-bit format has `65536` pairs of words, too
many for Lean's kernel at half a second each. This module checks a block of `289` pairs in each
of E4M3 and E5M2: the pairs with both arguments in `[1 / 2, 2]` in E4M3 and in `[1 / 4, 4]` in
E5M2, seventeen words each way. At each pair the binary32 result is certified and finite, and
it passes the single-rounding check, so the function computed in binary32 and rounded back is
`P (a, x)` or `Q (a, x)` rounded once.

* The four checks, with `LimitRounding.throughCheckedWhere₂`.
* The statements they give on the block.

This module is in the exhaustive tier of the tests (`FloatLibTests.Exhaustive`), outside the
default target. The default suite checks sixteen pairs of E4M3 in
`Conformance.BinaryInterchange.IncompleteGamma`.
-/

@[expose] public section

namespace FloatLibTests.Exhaustive.IncompleteGammaThrough

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open Model

/-- The pairs with both values between `lower` and `upper`. -/
def inBlock (lower upper a x : ℚ) : Bool :=
  decide (lower ≤ a ∧ a ≤ upper ∧ lower ≤ x ∧ x ≤ upper)

/-! ## The check at every pair of the block -/

/-- `igamma` through binary32 at every pair of E4M3 with both arguments in `[1 / 2, 2]`. -/
theorem igamma_checked_e4m3 :
    LimitRounding.throughCheckedWhere₂ FloatFormat.e4m3 FloatFormat.binary32
      (fun u v => igammaChecked u v) (inBlock (1 / 2) 2) = true := by
  decide +kernel

/-- `igammac` through binary32 at every pair of E4M3 with both arguments in `[1 / 2, 2]`. -/
theorem igammac_checked_e4m3 :
    LimitRounding.throughCheckedWhere₂ FloatFormat.e4m3 FloatFormat.binary32
      (fun u v => igammacChecked u v) (inBlock (1 / 2) 2) = true := by
  decide +kernel

/-- `igamma` through binary32 at every pair of E5M2 with both arguments in `[1 / 4, 4]`. -/
theorem igamma_checked_e5m2 :
    LimitRounding.throughCheckedWhere₂ FloatFormat.e5m2 FloatFormat.binary32
      (fun u v => igammaChecked u v) (inBlock (1 / 4) 4) = true := by
  decide +kernel

/-- `igammac` through binary32 at every pair of E5M2 with both arguments in `[1 / 4, 4]`. -/
theorem igammac_checked_e5m2 :
    LimitRounding.throughCheckedWhere₂ FloatFormat.e5m2 FloatFormat.binary32
      (fun u v => igammacChecked u v) (inBlock (1 / 4) 4) = true := by
  decide +kernel

/-! ## The statements -/

/-- In E4M3, `igamma` computed in binary32 and rounded back is `P (p, q)` rounded once, at every
pair of finite arguments in `[1 / 2, 2]`. -/
theorem igamma_e4m3 {a x : Model FloatFormat.e4m3} {p q : ℚ} (ha : toRat? a = some p)
    (hx : toRat? x = some q) (hp : 1 / 2 ≤ p ∧ p ≤ 2) (hq : 1 / 2 ≤ q ∧ q ≤ 2) :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.igamma p q) false
      (through₂ FloatFormat.e4m3 FloatFormat.binary32 (fun u v => igamma u v) a x) :=
  through_igamma_roundsTo (by decide) (by decide) (by decide) ha hx (by linarith [hp.1])
    (by linarith [hq.1])
    (LimitRounding.throughChecked₂_of_throughCheckedWhere₂ igamma_checked_e4m3 ha hx
      (decide_eq_true ⟨hp.1, hp.2, hq.1, hq.2⟩))

/-- In E4M3, `igammac` computed in binary32 and rounded back is `Q (p, q)` rounded once, at every
pair of finite arguments in `[1 / 2, 2]`. -/
theorem igammac_e4m3 {a x : Model FloatFormat.e4m3} {p q : ℚ} (ha : toRat? a = some p)
    (hx : toRat? x = some q) (hp : 1 / 2 ≤ p ∧ p ≤ 2) (hq : 1 / 2 ≤ q ∧ q ≤ 2) :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.igammac p q) false
      (through₂ FloatFormat.e4m3 FloatFormat.binary32 (fun u v => igammac u v) a x) :=
  through_igammac_roundsTo (by decide) (by decide) (by decide) ha hx (by linarith [hp.1])
    (by linarith [hq.1])
    (LimitRounding.throughChecked₂_of_throughCheckedWhere₂ igammac_checked_e4m3 ha hx
      (decide_eq_true ⟨hp.1, hp.2, hq.1, hq.2⟩))

/-- In E5M2, `igamma` computed in binary32 and rounded back is `P (p, q)` rounded once, at every
pair of finite arguments in `[1 / 4, 4]`. -/
theorem igamma_e5m2 {a x : Model FloatFormat.e5m2} {p q : ℚ} (ha : toRat? a = some p)
    (hx : toRat? x = some q) (hp : 1 / 4 ≤ p ∧ p ≤ 4) (hq : 1 / 4 ≤ q ∧ q ≤ 4) :
    RoundsTo FloatFormat.e5m2 .nearest (FloatLib.Numerics.igamma p q) false
      (through₂ FloatFormat.e5m2 FloatFormat.binary32 (fun u v => igamma u v) a x) :=
  through_igamma_roundsTo (by decide) (by decide) (by decide) ha hx (by linarith [hp.1])
    (by linarith [hq.1])
    (LimitRounding.throughChecked₂_of_throughCheckedWhere₂ igamma_checked_e5m2 ha hx
      (decide_eq_true ⟨hp.1, hp.2, hq.1, hq.2⟩))

/-- In E5M2, `igammac` computed in binary32 and rounded back is `Q (p, q)` rounded once, at every
pair of finite arguments in `[1 / 4, 4]`. -/
theorem igammac_e5m2 {a x : Model FloatFormat.e5m2} {p q : ℚ} (ha : toRat? a = some p)
    (hx : toRat? x = some q) (hp : 1 / 4 ≤ p ∧ p ≤ 4) (hq : 1 / 4 ≤ q ∧ q ≤ 4) :
    RoundsTo FloatFormat.e5m2 .nearest (FloatLib.Numerics.igammac p q) false
      (through₂ FloatFormat.e5m2 FloatFormat.binary32 (fun u v => igammac u v) a x) :=
  through_igammac_roundsTo (by decide) (by decide) (by decide) ha hx (by linarith [hp.1])
    (by linarith [hq.1])
    (LimitRounding.throughChecked₂_of_throughCheckedWhere₂ igammac_checked_e5m2 ha hx
      (decide_eq_true ⟨hp.1, hp.2, hq.1, hq.2⟩))

-- The theorems rest on the three standard axioms only.
run_cmd do
  for name in [``through_igamma_roundsTo, ``through_igammac_roundsTo,
      ``igamma_checked_e4m3, ``igamma_e4m3, ``igammac_checked_e4m3, ``igammac_e4m3,
      ``igamma_checked_e5m2, ``igamma_e5m2, ``igammac_checked_e5m2, ``igammac_e5m2] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Exhaustive.IncompleteGammaThrough
