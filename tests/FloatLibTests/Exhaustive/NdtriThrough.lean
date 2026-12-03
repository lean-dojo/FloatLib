/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.ErfThrough

/-!
# The inverse of the normal distribution function of the 8-bit formats, at every word

In E4M3, E5M2, E4M3FNUZ and E5M2FNUZ, `ndtri` computed in binary32 and rounded back is
`Numerics.ndtri` rounded once, at every finite argument strictly between zero and one. For each
format Lean's kernel evaluates `LimitRounding.throughCheckedWhere` at all those words: at each of
them the binary32 result is certified and finite, and it passes the single-rounding check.

* The four checks.
* The statements they give: the contract of one rounding of `Numerics.ndtri q`.

This module is in the exhaustive tier of the tests (`FloatLibTests.Exhaustive`), outside the
default target. The default suite checks sixteen words of E4M3 in
`Conformance.BinaryInterchange.ErfThrough`.
-/

@[expose] public section

namespace FloatLibTests.Exhaustive.NdtriThrough

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open Model

/-- The arguments of the check: strictly between zero and one. -/
def inDomain (q : ℚ) : Bool :=
  decide (0 < q ∧ q < 1)

/-! ## The check at every word of the domain -/

/-- `ndtri` through binary32 at every word of E4M3 in the domain. -/
theorem ndtri_checked_e4m3 :
    LimitRounding.throughCheckedWhere FloatFormat.e4m3 FloatFormat.binary32
      (fun y => ndtriChecked y) inDomain = true := by
  decide +kernel

/-- `ndtri` through binary32 at every word of E5M2 in the domain. -/
theorem ndtri_checked_e5m2 :
    LimitRounding.throughCheckedWhere FloatFormat.e5m2 FloatFormat.binary32
      (fun y => ndtriChecked y) inDomain = true := by
  decide +kernel

/-- `ndtri` through binary32 at every word of E4M3FNUZ in the domain. -/
theorem ndtri_checked_e4m3fnuz :
    LimitRounding.throughCheckedWhere FloatFormat.e4m3fnuz FloatFormat.binary32
      (fun y => ndtriChecked y) inDomain = true := by
  decide +kernel

/-- `ndtri` through binary32 at every word of E5M2FNUZ in the domain. -/
theorem ndtri_checked_e5m2fnuz :
    LimitRounding.throughCheckedWhere FloatFormat.e5m2fnuz FloatFormat.binary32
      (fun y => ndtriChecked y) inDomain = true := by
  decide +kernel

/-! ## The statements -/

/-- In E4M3, `ndtri` computed in binary32 and rounded back is `ndtri q` rounded once, at every
finite argument strictly between zero and one. -/
theorem ndtri_e4m3 {x : Model FloatFormat.e4m3} {q : ℚ} (hq : toRat? x = some q)
    (h0 : 0 < q) (h1 : q < 1) :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.ndtri q) (decide (q < 1 / 2))
      (through FloatFormat.e4m3 FloatFormat.binary32 (fun y => ndtri y) x) :=
  through_ndtri_roundsTo (by decide) (by decide) (by decide) hq h0 h1
    (LimitRounding.throughChecked_of_throughCheckedWhere ndtri_checked_e4m3 hq
      (decide_eq_true ⟨h0, h1⟩))

/-- In E5M2, `ndtri` computed in binary32 and rounded back is `ndtri q` rounded once, at every
finite argument strictly between zero and one. -/
theorem ndtri_e5m2 {x : Model FloatFormat.e5m2} {q : ℚ} (hq : toRat? x = some q)
    (h0 : 0 < q) (h1 : q < 1) :
    RoundsTo FloatFormat.e5m2 .nearest (FloatLib.Numerics.ndtri q) (decide (q < 1 / 2))
      (through FloatFormat.e5m2 FloatFormat.binary32 (fun y => ndtri y) x) :=
  through_ndtri_roundsTo (by decide) (by decide) (by decide) hq h0 h1
    (LimitRounding.throughChecked_of_throughCheckedWhere ndtri_checked_e5m2 hq
      (decide_eq_true ⟨h0, h1⟩))

/-- In E4M3FNUZ, `ndtri` computed in binary32 and rounded back is `ndtri q` rounded once, at every
finite argument strictly between zero and one. -/
theorem ndtri_e4m3fnuz {x : Model FloatFormat.e4m3fnuz} {q : ℚ} (hq : toRat? x = some q)
    (h0 : 0 < q) (h1 : q < 1) :
    RoundsTo FloatFormat.e4m3fnuz .nearest (FloatLib.Numerics.ndtri q) (decide (q < 1 / 2))
      (through FloatFormat.e4m3fnuz FloatFormat.binary32 (fun y => ndtri y) x) :=
  through_ndtri_roundsTo (by decide) (by decide) (by decide) hq h0 h1
    (LimitRounding.throughChecked_of_throughCheckedWhere ndtri_checked_e4m3fnuz hq
      (decide_eq_true ⟨h0, h1⟩))

/-- In E5M2FNUZ, `ndtri` computed in binary32 and rounded back is `ndtri q` rounded once, at every
finite argument strictly between zero and one. -/
theorem ndtri_e5m2fnuz {x : Model FloatFormat.e5m2fnuz} {q : ℚ} (hq : toRat? x = some q)
    (h0 : 0 < q) (h1 : q < 1) :
    RoundsTo FloatFormat.e5m2fnuz .nearest (FloatLib.Numerics.ndtri q) (decide (q < 1 / 2))
      (through FloatFormat.e5m2fnuz FloatFormat.binary32 (fun y => ndtri y) x) :=
  through_ndtri_roundsTo (by decide) (by decide) (by decide) hq h0 h1
    (LimitRounding.throughChecked_of_throughCheckedWhere ndtri_checked_e5m2fnuz hq
      (decide_eq_true ⟨h0, h1⟩))

-- The theorems rest on the three standard axioms only.
run_cmd do
  for name in [``through_ndtri_roundsTo, ``ndtri_checked_e4m3, ``ndtri_checked_e5m2,
      ``ndtri_checked_e4m3fnuz, ``ndtri_checked_e5m2fnuz, ``ndtri_e4m3, ``ndtri_e5m2,
      ``ndtri_e4m3fnuz, ``ndtri_e5m2fnuz] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Exhaustive.NdtriThrough
