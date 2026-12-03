/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.LogAddExpThrough

/-!
# The logarithm of a sum of two exponentials of the 8-bit formats, on blocks of pairs

In E4M3 and E5M2, `logAddExp` computed in binary32 and rounded back is `log (exp x + exp y)`
rounded once on a block of pairs of both signs: both magnitudes in `[1, 2]` for E4M3, 324
pairs, and in `[1 / 2, 4]` for E5M2, 676 pairs. For each format Lean's kernel evaluates
`LimitRounding.throughCheckedWhere₂` on the block. The statement at one pair,
`through_logAddExp_roundsTo`, holds at every pair that passes the check. A step of a running
reduction taken through binary32 rounds once when its pair is in the block. A block is not
closed under the function, so a later step can leave it: in E4M3, `logAddExp 2 2` is `2.75`.

This module is in the exhaustive tier of the tests (`FloatLibTests.Exhaustive`), outside the
default target. The default suite checks sixteen pairs of E4M3 in
`Conformance.BinaryInterchange.LogAddExp`.
-/

@[expose] public section

namespace FloatLibTests.Exhaustive.LogAddExpThrough

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open Model

/-- The pairs with both magnitudes between `lower` and `upper`. -/
def inBlock (lower upper x y : ℚ) : Bool :=
  decide (lower ≤ |x| ∧ |x| ≤ upper ∧ lower ≤ |y| ∧ |y| ≤ upper)

/-! ## The check at every pair of the block -/

/-- `logAddExp` through binary32 at every pair of E4M3 with both magnitudes in `[1, 2]`. -/
theorem logAddExp_checked_e4m3 :
    LimitRounding.throughCheckedWhere₂ FloatFormat.e4m3 FloatFormat.binary32
      (fun u v => logAddExpChecked u v) (inBlock 1 2) = true := by
  decide +kernel

/-- `logAddExp` through binary32 at every pair of E5M2 with both magnitudes in
`[1 / 2, 4]`. -/
theorem logAddExp_checked_e5m2 :
    LimitRounding.throughCheckedWhere₂ FloatFormat.e5m2 FloatFormat.binary32
      (fun u v => logAddExpChecked u v) (inBlock (1 / 2) 4) = true := by
  decide +kernel

/-! ## The statements -/

/-- In E4M3, `logAddExp` computed in binary32 and rounded back is `log (exp p + exp q)` rounded
once, at every pair of finite arguments with both magnitudes in `[1, 2]`. -/
theorem logAddExp_e4m3 {x y : Model FloatFormat.e4m3} {p q : ℚ} (hx : toRat? x = some p)
    (hy : toRat? y = some q) (hp : 1 ≤ |p| ∧ |p| ≤ 2) (hq : 1 ≤ |q| ∧ |q| ≤ 2) :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.logAddExp p q)
      (decide (FloatLib.Numerics.logAddExp p q < 0))
      (through₂ FloatFormat.e4m3 FloatFormat.binary32 (fun u v => logAddExp u v) x y) :=
  through_logAddExp_roundsTo (by decide) (by decide) (by decide) hx hy
    (LimitRounding.throughChecked₂_of_throughCheckedWhere₂ logAddExp_checked_e4m3 hx hy
      (decide_eq_true ⟨hp.1, hp.2, hq.1, hq.2⟩))

/-- In E5M2, `logAddExp` computed in binary32 and rounded back is `log (exp p + exp q)` rounded
once, at every pair of finite arguments with both magnitudes in `[1 / 2, 4]`. -/
theorem logAddExp_e5m2 {x y : Model FloatFormat.e5m2} {p q : ℚ} (hx : toRat? x = some p)
    (hy : toRat? y = some q) (hp : 1 / 2 ≤ |p| ∧ |p| ≤ 4) (hq : 1 / 2 ≤ |q| ∧ |q| ≤ 4) :
    RoundsTo FloatFormat.e5m2 .nearest (FloatLib.Numerics.logAddExp p q)
      (decide (FloatLib.Numerics.logAddExp p q < 0))
      (through₂ FloatFormat.e5m2 FloatFormat.binary32 (fun u v => logAddExp u v) x y) :=
  through_logAddExp_roundsTo (by decide) (by decide) (by decide) hx hy
    (LimitRounding.throughChecked₂_of_throughCheckedWhere₂ logAddExp_checked_e5m2 hx hy
      (decide_eq_true ⟨hp.1, hp.2, hq.1, hq.2⟩))

-- The theorems rest on the three standard axioms only.
run_cmd do
  for name in [``through_logAddExp_roundsTo, ``logAddExp_checked_e4m3,
      ``logAddExp_checked_e5m2, ``logAddExp_e4m3, ``logAddExp_e5m2] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Exhaustive.LogAddExpThrough
