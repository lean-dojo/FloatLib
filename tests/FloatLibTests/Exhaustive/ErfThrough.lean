/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.ErfThrough

/-!
# The error function of the 8-bit formats, through binary32, at every word

In E4M3, E5M2, E4M3FNUZ and E5M2FNUZ, `erfc` computed in binary32 and rounded back is the real
function rounded once at every finite argument, and `erf` at every finite argument that is not
zero, where `erf (±0) = ±0` is the rule of the function. For each format Lean's kernel evaluates
`Model.throughCheckedFailures` at all 256 words, and the list is empty: at every word the
binary32 result has a true flag, and every finite binary32 result passes the single-rounding
check.

* The eight lists, one for each function and format.
* The statements they give for the four formats: the contract of one rounding of `erf q` at
  the finite arguments `q ≠ 0`, and of `erfc q` at all finite arguments.

This module is in the exhaustive tier of the tests (`FloatLibTests.Exhaustive`), outside the
default target. The default suite checks sixteen
words of E4M3 in `Conformance.BinaryInterchange.ErfThrough`.
-/

@[expose] public section

namespace FloatLibTests.Exhaustive.ErfThrough

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open Model

/-! ## The check at every word -/

/-- `erf` through binary32 at every word of E4M3 and of E5M2: the binary32 result has a true
flag, and where it is finite it passes the single-rounding check. -/
theorem erf_failures :
    throughCheckedFailures FloatFormat.e4m3 FloatFormat.binary32 (fun y => erfChecked y) = [] ∧
      throughCheckedFailures FloatFormat.e5m2 FloatFormat.binary32 (fun y => erfChecked y) =
        [] := by
  decide +kernel

/-- The same at every word of E4M3FNUZ and of E5M2FNUZ, the formats with one zero and no
infinity. -/
theorem erf_failures_fnuz :
    throughCheckedFailures FloatFormat.e4m3fnuz FloatFormat.binary32
        (fun y => erfChecked y) = [] ∧
      throughCheckedFailures FloatFormat.e5m2fnuz FloatFormat.binary32
        (fun y => erfChecked y) = [] := by
  decide +kernel

/-- `erfc` through binary32 at every word of E4M3 and of E5M2: the binary32 result has a true
flag, and where it is finite it passes the single-rounding check. -/
theorem erfc_failures :
    throughCheckedFailures FloatFormat.e4m3 FloatFormat.binary32 (fun y => erfcChecked y) = [] ∧
      throughCheckedFailures FloatFormat.e5m2 FloatFormat.binary32 (fun y => erfcChecked y) =
        [] := by
  decide +kernel

/-- The same at every word of E4M3FNUZ and of E5M2FNUZ. -/
theorem erfc_failures_fnuz :
    throughCheckedFailures FloatFormat.e4m3fnuz FloatFormat.binary32
        (fun y => erfcChecked y) = [] ∧
      throughCheckedFailures FloatFormat.e5m2fnuz FloatFormat.binary32
        (fun y => erfcChecked y) = [] := by
  decide +kernel

/-! ## The functions of the 8-bit formats -/

/-- Binary32 holds two: the word `0x40000000` is two. -/
theorem two_le_posMaxFinite_binary32 :
    (2 : ℝ) ≤ toReal (posMaxFinite FloatFormat.binary32) := by
  have hq : toRat? (Model.ofNatBits 0x40000000 : Model FloatFormat.binary32) = some 2 := by
    decide +kernel
  have h := abs_toReal_le_posMaxFinite_of_isFinite
    (Model.ofNatBits 0x40000000 : Model FloatFormat.binary32)
    (Algebraic.isFinite_of_toRat?_eq_some hq)
  rw [Algebraic.toReal_of_toRat?_eq_some hq] at h
  simpa using h

/-- In E4M3, `erf` computed in binary32 and rounded back is `erf q` rounded once, at every finite
nonzero argument. -/
theorem erf_e4m3 {x : Model FloatFormat.e4m3} {q : ℚ} (hq : toRat? x = some q) (hne : q ≠ 0) :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.erf q) (decide (q < 0))
      (through FloatFormat.e4m3 FloatFormat.binary32 (fun y => erf y) x) :=
  through_erf_roundsTo (by decide) (by decide) (by decide) hq hne
    (by rw [erf_failures.1]; exact List.not_mem_nil)

/-- The same in E5M2, E4M3FNUZ and E5M2FNUZ. -/
theorem erf_e5m2 {x : Model FloatFormat.e5m2} {q : ℚ} (hq : toRat? x = some q) (hne : q ≠ 0) :
    RoundsTo FloatFormat.e5m2 .nearest (FloatLib.Numerics.erf q) (decide (q < 0))
      (through FloatFormat.e5m2 FloatFormat.binary32 (fun y => erf y) x) :=
  through_erf_roundsTo (by decide) (by decide) (by decide) hq hne
    (by rw [erf_failures.2]; exact List.not_mem_nil)

@[inherit_doc erf_e5m2]
theorem erf_e4m3fnuz {x : Model FloatFormat.e4m3fnuz} {q : ℚ} (hq : toRat? x = some q)
    (hne : q ≠ 0) :
    RoundsTo FloatFormat.e4m3fnuz .nearest (FloatLib.Numerics.erf q) (decide (q < 0))
      (through FloatFormat.e4m3fnuz FloatFormat.binary32 (fun y => erf y) x) :=
  through_erf_roundsTo (by decide) (by decide) (by decide) hq hne
    (by rw [erf_failures_fnuz.1]; exact List.not_mem_nil)

@[inherit_doc erf_e5m2]
theorem erf_e5m2fnuz {x : Model FloatFormat.e5m2fnuz} {q : ℚ} (hq : toRat? x = some q)
    (hne : q ≠ 0) :
    RoundsTo FloatFormat.e5m2fnuz .nearest (FloatLib.Numerics.erf q) (decide (q < 0))
      (through FloatFormat.e5m2fnuz FloatFormat.binary32 (fun y => erf y) x) :=
  through_erf_roundsTo (by decide) (by decide) (by decide) hq hne
    (by rw [erf_failures_fnuz.2]; exact List.not_mem_nil)

/-- In E4M3, `erfc` computed in binary32 and rounded back is `erfc q` rounded once, at every
finite argument. -/
theorem erfc_e4m3 {x : Model FloatFormat.e4m3} {q : ℚ} (hq : toRat? x = some q) :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.erfc q) false
      (through FloatFormat.e4m3 FloatFormat.binary32 (fun y => erfc y) x) :=
  through_erfc_roundsTo (by decide) (by decide) (by decide) two_le_posMaxFinite_binary32 hq
    (by rw [erfc_failures.1]; exact List.not_mem_nil)

/-- The same in E5M2, E4M3FNUZ and E5M2FNUZ. -/
theorem erfc_e5m2 {x : Model FloatFormat.e5m2} {q : ℚ} (hq : toRat? x = some q) :
    RoundsTo FloatFormat.e5m2 .nearest (FloatLib.Numerics.erfc q) false
      (through FloatFormat.e5m2 FloatFormat.binary32 (fun y => erfc y) x) :=
  through_erfc_roundsTo (by decide) (by decide) (by decide) two_le_posMaxFinite_binary32 hq
    (by rw [erfc_failures.2]; exact List.not_mem_nil)

@[inherit_doc erfc_e5m2]
theorem erfc_e4m3fnuz {x : Model FloatFormat.e4m3fnuz} {q : ℚ} (hq : toRat? x = some q) :
    RoundsTo FloatFormat.e4m3fnuz .nearest (FloatLib.Numerics.erfc q) false
      (through FloatFormat.e4m3fnuz FloatFormat.binary32 (fun y => erfc y) x) :=
  through_erfc_roundsTo (by decide) (by decide) (by decide) two_le_posMaxFinite_binary32 hq
    (by rw [erfc_failures_fnuz.1]; exact List.not_mem_nil)

@[inherit_doc erfc_e5m2]
theorem erfc_e5m2fnuz {x : Model FloatFormat.e5m2fnuz} {q : ℚ} (hq : toRat? x = some q) :
    RoundsTo FloatFormat.e5m2fnuz .nearest (FloatLib.Numerics.erfc q) false
      (through FloatFormat.e5m2fnuz FloatFormat.binary32 (fun y => erfc y) x) :=
  through_erfc_roundsTo (by decide) (by decide) (by decide) two_le_posMaxFinite_binary32 hq
    (by rw [erfc_failures_fnuz.2]; exact List.not_mem_nil)

-- The theorems rest on the three standard axioms only.
run_cmd do
  for name in [``through_erf_roundsTo, ``through_erfc_roundsTo,
      ``LimitRounding.through_unary_roundsTo, ``through_roundsTo_of_throughChecked,
      ``throughChecked_of_isFinite_of_not_mem, ``erf_failures,
      ``erf_failures_fnuz, ``erfc_failures, ``erfc_failures_fnuz, ``erf_e4m3, ``erf_e5m2,
      ``erf_e4m3fnuz, ``erf_e5m2fnuz, ``erfc_e4m3, ``erfc_e5m2, ``erfc_e4m3fnuz,
      ``erfc_e5m2fnuz] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Exhaustive.ErfThrough
