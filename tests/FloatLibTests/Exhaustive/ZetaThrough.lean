/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.GammaThrough

/-!
# The Hurwitz zeta function of E4M3 and E5M2, through binary32, on a block of pairs

`zeta` takes two arguments, and an 8-bit format has `65536` pairs of words. This module checks
a block of pairs in each of E4M3 and E5M2: the multiples `s` of `1 / 2` with
`1 < s ≤ 4` and `1 / 2 ≤ q ≤ 2` in E4M3, `102` pairs, and with `1 < s ≤ 16` and `1 / 4 ≤ q ≤ 4` in
E5M2, `238` pairs. At each pair the binary32 result is certified and finite, and it passes the
single-rounding check, so the function computed in binary32 and rounded back is `ζ (s, q)`
rounded once.

* The two checks, with `LimitRounding.throughCheckedWhere₂`.
* The statements they give on the block.

This module is in the exhaustive tier of the tests (`FloatLibTests.Exhaustive`), outside the
default target. The default suite checks sixteen pairs of E4M3 in
`Conformance.BinaryInterchange.Zeta`.
-/

@[expose] public section

namespace FloatLibTests.Exhaustive.ZetaThrough

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open Model

/-- The pairs with a multiple `s` of `1 / 2`, `1 < s ≤ top` and `lower ≤ q ≤ upper`. -/
def inBlock (top lower upper s q : ℚ) : Bool :=
  decide ((2 * s).den = 1 ∧ 1 < s ∧ s ≤ top ∧ lower ≤ q ∧ q ≤ upper)

/-! ## The check at every pair of the block -/

set_option maxHeartbeats 400000 in
-- The kernel checks every pair of the block, which needs more than the default limit.
/-- `zeta` through binary32 at every pair of E4M3 with a multiple `s` of `1 / 2`, `1 < s ≤ 4`
and `1 / 2 ≤ q ≤ 2`. -/
theorem zeta_checked_e4m3 :
    LimitRounding.throughCheckedWhere₂ FloatFormat.e4m3 FloatFormat.binary32
      (fun a b => zetaChecked a b) (inBlock 4 (1 / 2) 2) = true := by
  decide +kernel

set_option maxHeartbeats 400000 in
-- The kernel checks every pair of the block, which needs more than the default limit.
/-- `zeta` through binary32 at every pair of E5M2 with a multiple `s` of `1 / 2`, `1 < s ≤ 16`
and `1 / 4 ≤ q ≤ 4`. -/
theorem zeta_checked_e5m2 :
    LimitRounding.throughCheckedWhere₂ FloatFormat.e5m2 FloatFormat.binary32
      (fun a b => zetaChecked a b) (inBlock 16 (1 / 4) 4) = true := by
  decide +kernel

/-! ## The statements -/

/-- In E4M3, `zeta` computed in binary32 and rounded back is `ζ (u, v)` rounded once, at every
pair of finite arguments with a multiple `u` of `1 / 2`, `1 < u ≤ 4` and `1 / 2 ≤ v ≤ 2`. -/
theorem zeta_e4m3 {s q : Model FloatFormat.e4m3} {u v : ℚ} (hs : toRat? s = some u)
    (hq : toRat? q = some v) (hhalf : (2 * u).den = 1) (hu : 1 < u ∧ u ≤ 4)
    (hv : 1 / 2 ≤ v ∧ v ≤ 2) :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.zeta u v) false
      (through₂ FloatFormat.e4m3 FloatFormat.binary32 (fun a b => zeta a b) s q) :=
  through_zeta_roundsTo (by decide) (by decide) (by decide) hs hq hu.1 (by linarith [hv.1])
    (LimitRounding.throughChecked₂_of_throughCheckedWhere₂ zeta_checked_e4m3 hs hq
      (decide_eq_true ⟨hhalf, hu.1, hu.2, hv.1, hv.2⟩))

/-- In E5M2, `zeta` computed in binary32 and rounded back is `ζ (u, v)` rounded once, at every
pair of finite arguments with a multiple `u` of `1 / 2`, `1 < u ≤ 16` and `1 / 4 ≤ v ≤ 4`. -/
theorem zeta_e5m2 {s q : Model FloatFormat.e5m2} {u v : ℚ} (hs : toRat? s = some u)
    (hq : toRat? q = some v) (hhalf : (2 * u).den = 1) (hu : 1 < u ∧ u ≤ 16)
    (hv : 1 / 4 ≤ v ∧ v ≤ 4) :
    RoundsTo FloatFormat.e5m2 .nearest (FloatLib.Numerics.zeta u v) false
      (through₂ FloatFormat.e5m2 FloatFormat.binary32 (fun a b => zeta a b) s q) :=
  through_zeta_roundsTo (by decide) (by decide) (by decide) hs hq hu.1 (by linarith [hv.1])
    (LimitRounding.throughChecked₂_of_throughCheckedWhere₂ zeta_checked_e5m2 hs hq
      (decide_eq_true ⟨hhalf, hu.1, hu.2, hv.1, hv.2⟩))

-- The theorems rest on the three standard axioms only.
run_cmd do
  for name in [``through_zeta_roundsTo, ``zeta_checked_e4m3, ``zeta_e4m3, ``zeta_checked_e5m2,
      ``zeta_e5m2] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Exhaustive.ZetaThrough
