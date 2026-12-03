/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.ErfThrough

/-!
# The inverse error function of the 8-bit formats, through binary32, at every word

In E4M3, E5M2, E4M3FNUZ and E5M2FNUZ, `erfInv` computed in binary32 and rounded back is
`Numerics.erfInv` rounded once, at every finite nonzero argument of magnitude below one. For
each format Lean's kernel evaluates `LimitRounding.throughCheckedWhere` at all those words: at
each of them the binary32 result is certified and finite, and it passes the single-rounding
check.

* The four checks.
* The statements they give: the contract of one rounding of `Numerics.erfInv q`.

This module is in the exhaustive tier of the tests (`FloatLibTests.Exhaustive`), outside the
default target. The default suite checks sixteen words of E4M3 in
`Conformance.BinaryInterchange.ErfThrough`.
-/

@[expose] public section

namespace FloatLibTests.Exhaustive.ErfInvThrough

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open Model

/-- The arguments of the check: not zero, and of magnitude below one. -/
def inDomain (q : ℚ) : Bool :=
  decide (q ≠ 0 ∧ |q| < 1)

/-! ## The check at every word of the domain -/

/-- `erfInv` through binary32 at every word of E4M3 in the domain. -/
theorem erfInv_checked_e4m3 :
    LimitRounding.throughCheckedWhere FloatFormat.e4m3 FloatFormat.binary32
      (fun y => erfInvChecked y) inDomain = true := by
  decide +kernel

/-- `erfInv` through binary32 at every word of E5M2 in the domain. -/
theorem erfInv_checked_e5m2 :
    LimitRounding.throughCheckedWhere FloatFormat.e5m2 FloatFormat.binary32
      (fun y => erfInvChecked y) inDomain = true := by
  decide +kernel

/-- `erfInv` through binary32 at every word of E4M3FNUZ in the domain. -/
theorem erfInv_checked_e4m3fnuz :
    LimitRounding.throughCheckedWhere FloatFormat.e4m3fnuz FloatFormat.binary32
      (fun y => erfInvChecked y) inDomain = true := by
  decide +kernel

/-- `erfInv` through binary32 at every word of E5M2FNUZ in the domain. -/
theorem erfInv_checked_e5m2fnuz :
    LimitRounding.throughCheckedWhere FloatFormat.e5m2fnuz FloatFormat.binary32
      (fun y => erfInvChecked y) inDomain = true := by
  decide +kernel

/-! ## The statements -/

/-- In E4M3, `erfInv` computed in binary32 and rounded back is `erfInv q` rounded once, at
every finite nonzero argument of magnitude below one. -/
theorem erfInv_e4m3 {x : Model FloatFormat.e4m3} {q : ℚ} (hq : toRat? x = some q)
    (hne : q ≠ 0) (hmagnitude : |q| < 1) :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.erfInv q) (decide (q < 0))
      (through FloatFormat.e4m3 FloatFormat.binary32 (fun y => erfInv y) x) :=
  through_erfInv_roundsTo (by decide) (by decide) (by decide) hq hne hmagnitude
    (LimitRounding.throughChecked_of_throughCheckedWhere erfInv_checked_e4m3 hq
      (decide_eq_true ⟨hne, hmagnitude⟩))

/-- In E5M2, `erfInv` computed in binary32 and rounded back is `erfInv q` rounded once, at
every finite nonzero argument of magnitude below one. -/
theorem erfInv_e5m2 {x : Model FloatFormat.e5m2} {q : ℚ} (hq : toRat? x = some q)
    (hne : q ≠ 0) (hmagnitude : |q| < 1) :
    RoundsTo FloatFormat.e5m2 .nearest (FloatLib.Numerics.erfInv q) (decide (q < 0))
      (through FloatFormat.e5m2 FloatFormat.binary32 (fun y => erfInv y) x) :=
  through_erfInv_roundsTo (by decide) (by decide) (by decide) hq hne hmagnitude
    (LimitRounding.throughChecked_of_throughCheckedWhere erfInv_checked_e5m2 hq
      (decide_eq_true ⟨hne, hmagnitude⟩))

/-- In E4M3FNUZ, `erfInv` computed in binary32 and rounded back is `erfInv q` rounded once, at
every finite nonzero argument of magnitude below one. -/
theorem erfInv_e4m3fnuz {x : Model FloatFormat.e4m3fnuz} {q : ℚ} (hq : toRat? x = some q)
    (hne : q ≠ 0) (hmagnitude : |q| < 1) :
    RoundsTo FloatFormat.e4m3fnuz .nearest (FloatLib.Numerics.erfInv q) (decide (q < 0))
      (through FloatFormat.e4m3fnuz FloatFormat.binary32 (fun y => erfInv y) x) :=
  through_erfInv_roundsTo (by decide) (by decide) (by decide) hq hne hmagnitude
    (LimitRounding.throughChecked_of_throughCheckedWhere erfInv_checked_e4m3fnuz hq
      (decide_eq_true ⟨hne, hmagnitude⟩))

/-- In E5M2FNUZ, `erfInv` computed in binary32 and rounded back is `erfInv q` rounded once, at
every finite nonzero argument of magnitude below one. -/
theorem erfInv_e5m2fnuz {x : Model FloatFormat.e5m2fnuz} {q : ℚ} (hq : toRat? x = some q)
    (hne : q ≠ 0) (hmagnitude : |q| < 1) :
    RoundsTo FloatFormat.e5m2fnuz .nearest (FloatLib.Numerics.erfInv q) (decide (q < 0))
      (through FloatFormat.e5m2fnuz FloatFormat.binary32 (fun y => erfInv y) x) :=
  through_erfInv_roundsTo (by decide) (by decide) (by decide) hq hne hmagnitude
    (LimitRounding.throughChecked_of_throughCheckedWhere erfInv_checked_e5m2fnuz hq
      (decide_eq_true ⟨hne, hmagnitude⟩))

-- The theorems rest on the three standard axioms only.
run_cmd do
  for name in [``through_erfInv_roundsTo, ``erfInv_checked_e4m3, ``erfInv_checked_e5m2,
      ``erfInv_checked_e4m3fnuz, ``erfInv_checked_e5m2fnuz, ``erfInv_e4m3, ``erfInv_e5m2,
      ``erfInv_e4m3fnuz, ``erfInv_e5m2fnuz] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Exhaustive.ErfInvThrough
