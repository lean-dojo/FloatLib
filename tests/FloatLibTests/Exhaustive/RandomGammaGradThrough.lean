/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.IncompleteGammaThrough

/-!
# The derivative of a gamma sample of the 8-bit formats, on blocks of pairs

In E4M3 and E5M2, `randomGammaGrad` computed in binary32 and rounded back is
`Numerics.randomGammaGrad a x = -(∂P / ∂a) / (∂P / ∂x)` rounded once on a block of pairs: both
arguments in `[1 / 2, 2]` for E4M3 and in `[1 / 4, 4]` for E5M2, 289 pairs each. For each
format Lean's kernel evaluates `LimitRounding.throughCheckedWhere₂` on the block. The statement
at one pair, `through_randomGammaGrad_roundsTo`, holds at every pair that passes the check.

This module is in the exhaustive tier of the tests (`FloatLibTests.Exhaustive`), outside the
default target. The default suite checks sixteen pairs of E4M3 in
`Conformance.BinaryInterchange.RandomGammaGrad`.
-/

@[expose] public section

namespace FloatLibTests.Exhaustive.RandomGammaGradThrough

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open Model

/-- The pairs with both values between `lower` and `upper`. -/
def inBlock (lower upper a x : ℚ) : Bool :=
  decide (lower ≤ a ∧ a ≤ upper ∧ lower ≤ x ∧ x ≤ upper)

/-! ## The check at every pair of the block -/

/-- `randomGammaGrad` through binary32 at every pair of E4M3 with both arguments in
`[1 / 2, 2]`. -/
theorem randomGammaGrad_checked_e4m3 :
    LimitRounding.throughCheckedWhere₂ FloatFormat.e4m3 FloatFormat.binary32
      (fun u v => randomGammaGradChecked u v) (inBlock (1 / 2) 2) = true := by
  decide +kernel

/-- `randomGammaGrad` through binary32 at every pair of E5M2 with both arguments in
`[1 / 4, 4]`. -/
theorem randomGammaGrad_checked_e5m2 :
    LimitRounding.throughCheckedWhere₂ FloatFormat.e5m2 FloatFormat.binary32
      (fun u v => randomGammaGradChecked u v) (inBlock (1 / 4) 4) = true := by
  decide +kernel

/-! ## The statements -/

/-- In E4M3, `randomGammaGrad` computed in binary32 and rounded back is
`Numerics.randomGammaGrad p q` rounded once, at every pair of finite arguments in
`[1 / 2, 2]`. -/
theorem randomGammaGrad_e4m3 {a x : Model FloatFormat.e4m3} {p q : ℚ} (ha : toRat? a = some p)
    (hx : toRat? x = some q) (hp : 1 / 2 ≤ p ∧ p ≤ 2) (hq : 1 / 2 ≤ q ∧ q ≤ 2) :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.randomGammaGrad p q)
      (decide (FloatLib.Numerics.randomGammaGrad p q < 0))
      (through₂ FloatFormat.e4m3 FloatFormat.binary32 (fun u v => randomGammaGrad u v) a x) :=
  through_randomGammaGrad_roundsTo (by decide) (by decide) (by decide) ha hx
    (by linarith [hp.1]) (by linarith [hq.1])
    (LimitRounding.throughChecked₂_of_throughCheckedWhere₂ randomGammaGrad_checked_e4m3 ha hx
      (decide_eq_true ⟨hp.1, hp.2, hq.1, hq.2⟩))

/-- In E5M2, `randomGammaGrad` computed in binary32 and rounded back is
`Numerics.randomGammaGrad p q` rounded once, at every pair of finite arguments in
`[1 / 4, 4]`. -/
theorem randomGammaGrad_e5m2 {a x : Model FloatFormat.e5m2} {p q : ℚ} (ha : toRat? a = some p)
    (hx : toRat? x = some q) (hp : 1 / 4 ≤ p ∧ p ≤ 4) (hq : 1 / 4 ≤ q ∧ q ≤ 4) :
    RoundsTo FloatFormat.e5m2 .nearest (FloatLib.Numerics.randomGammaGrad p q)
      (decide (FloatLib.Numerics.randomGammaGrad p q < 0))
      (through₂ FloatFormat.e5m2 FloatFormat.binary32 (fun u v => randomGammaGrad u v) a x) :=
  through_randomGammaGrad_roundsTo (by decide) (by decide) (by decide) ha hx
    (by linarith [hp.1]) (by linarith [hq.1])
    (LimitRounding.throughChecked₂_of_throughCheckedWhere₂ randomGammaGrad_checked_e5m2 ha hx
      (decide_eq_true ⟨hp.1, hp.2, hq.1, hq.2⟩))

-- The theorems rest on the three standard axioms only.
run_cmd do
  for name in [``through_randomGammaGrad_roundsTo, ``randomGammaGrad_checked_e4m3,
      ``randomGammaGrad_checked_e5m2, ``randomGammaGrad_e4m3, ``randomGammaGrad_e5m2] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Exhaustive.RandomGammaGradThrough
