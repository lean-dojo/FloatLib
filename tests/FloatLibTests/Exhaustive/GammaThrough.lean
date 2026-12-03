/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.GammaThrough

/-!
# The logarithm of the gamma function and the digamma function of the 8-bit formats

In E4M3, E5M2, E4M3FNUZ and E5M2FNUZ, `lgamma` computed in binary32 and rounded back is
`log |Γ x|` rounded once, at every finite argument that is not zero or a negative integer. The
check is exhaustive: for each format Lean's kernel evaluates `Model.throughCheckedFailures` and
`Model.throughNonfinite` at all 256 words. The first list is empty, and the second is
`poleWords`: the words that are not finite, the zeros and the negative integers. So at every
other word the binary32 result is finite and certified, and it passes the single-rounding check.

* The lists of the four formats.
* The statements they give, for all finite arguments of the four formats that are not poles: the
  contract of one rounding of `Numerics.lgamma q`.

The same holds for `digamma`, with the same two lists.

This module is in the exhaustive tier of the tests (`FloatLibTests.Exhaustive`), outside the
default target. The default suite checks sixteen words of E4M3 in
`Conformance.BinaryInterchange.GammaThrough`.
-/

@[expose] public section

namespace FloatLibTests.Exhaustive.GammaThrough

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open Model

/-- The words of a format that are not finite, or that are zero or a negative integer: where
`lgamma` has no finite value. -/
def poleWords (fmt : FloatFormat) : List Nat :=
  (List.range (2 ^ fmt.bitWidth)).filter fun word =>
    match toRat? (ofNatBits word : Model fmt) with
    | some q => decide (q ≤ 0 ∧ q.den = 1)
    | none => true

/-- The word of a finite argument that is not zero or a negative integer is not a pole word. -/
theorem not_mem_poleWords {fmt : FloatFormat} {x : Model fmt} {q : ℚ} (hq : toRat? x = some q)
    (hpole : ∀ m : ℕ, q ≠ -(m : ℚ)) : x.toNatBits ∉ poleWords fmt := by
  unfold poleWords
  simp only [List.mem_filter, List.mem_range, not_and]
  intro _
  rw [ofNatBits_toNatBits, hq]
  simpa using not_pole_of_ne_neg_natCast hpole

/-! ## The check at every word -/

/-- `lgamma` through binary32 at every word of E4M3: the binary32 result has a true flag, and
outside the pole words it is finite and passes the single-rounding check. -/
theorem lgamma_checks_e4m3 :
    throughCheckedFailures FloatFormat.e4m3 FloatFormat.binary32
        (fun y => lgammaChecked y) = [] ∧
      throughNonfinite FloatFormat.e4m3 FloatFormat.binary32 (fun y => lgammaChecked y) =
        poleWords FloatFormat.e4m3 := by
  decide +kernel

/-- The same at every word of E5M2, whose largest argument is `57344`. -/
theorem lgamma_checks_e5m2 :
    throughCheckedFailures FloatFormat.e5m2 FloatFormat.binary32
        (fun y => lgammaChecked y) = [] ∧
      throughNonfinite FloatFormat.e5m2 FloatFormat.binary32 (fun y => lgammaChecked y) =
        poleWords FloatFormat.e5m2 := by
  decide +kernel

/-- The same at every word of E4M3FNUZ, a format with one zero and no infinity. -/
theorem lgamma_checks_e4m3fnuz :
    throughCheckedFailures FloatFormat.e4m3fnuz FloatFormat.binary32
        (fun y => lgammaChecked y) = [] ∧
      throughNonfinite FloatFormat.e4m3fnuz FloatFormat.binary32 (fun y => lgammaChecked y) =
        poleWords FloatFormat.e4m3fnuz := by
  decide +kernel

/-- The same at every word of E5M2FNUZ. -/
theorem lgamma_checks_e5m2fnuz :
    throughCheckedFailures FloatFormat.e5m2fnuz FloatFormat.binary32
        (fun y => lgammaChecked y) = [] ∧
      throughNonfinite FloatFormat.e5m2fnuz FloatFormat.binary32 (fun y => lgammaChecked y) =
        poleWords FloatFormat.e5m2fnuz := by
  decide +kernel

/-! ## The function of the 8-bit formats -/

/-- In E4M3, `lgamma` computed in binary32 and rounded back is `log |Γ q|` rounded once, at every
finite argument that is not zero or a negative integer. -/
theorem lgamma_e4m3 {x : Model FloatFormat.e4m3} {q : ℚ} (hq : toRat? x = some q)
    (hpole : ∀ m : ℕ, q ≠ -(m : ℚ)) :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.lgamma q)
      (decide (FloatLib.Numerics.lgamma q < 0))
      (through FloatFormat.e4m3 FloatFormat.binary32 (fun y => lgamma y) x) :=
  through_lgamma_roundsTo (by decide) (by decide) (by decide) hq hpole
    (by rw [lgamma_checks_e4m3.2]; exact not_mem_poleWords hq hpole)
    (by rw [lgamma_checks_e4m3.1]; exact List.not_mem_nil)

/-- The same in E5M2, E4M3FNUZ and E5M2FNUZ. -/
theorem lgamma_e5m2 {x : Model FloatFormat.e5m2} {q : ℚ} (hq : toRat? x = some q)
    (hpole : ∀ m : ℕ, q ≠ -(m : ℚ)) :
    RoundsTo FloatFormat.e5m2 .nearest (FloatLib.Numerics.lgamma q)
      (decide (FloatLib.Numerics.lgamma q < 0))
      (through FloatFormat.e5m2 FloatFormat.binary32 (fun y => lgamma y) x) :=
  through_lgamma_roundsTo (by decide) (by decide) (by decide) hq hpole
    (by rw [lgamma_checks_e5m2.2]; exact not_mem_poleWords hq hpole)
    (by rw [lgamma_checks_e5m2.1]; exact List.not_mem_nil)

@[inherit_doc lgamma_e5m2]
theorem lgamma_e4m3fnuz {x : Model FloatFormat.e4m3fnuz} {q : ℚ} (hq : toRat? x = some q)
    (hpole : ∀ m : ℕ, q ≠ -(m : ℚ)) :
    RoundsTo FloatFormat.e4m3fnuz .nearest (FloatLib.Numerics.lgamma q)
      (decide (FloatLib.Numerics.lgamma q < 0))
      (through FloatFormat.e4m3fnuz FloatFormat.binary32 (fun y => lgamma y) x) :=
  through_lgamma_roundsTo (by decide) (by decide) (by decide) hq hpole
    (by rw [lgamma_checks_e4m3fnuz.2]; exact not_mem_poleWords hq hpole)
    (by rw [lgamma_checks_e4m3fnuz.1]; exact List.not_mem_nil)

@[inherit_doc lgamma_e5m2]
theorem lgamma_e5m2fnuz {x : Model FloatFormat.e5m2fnuz} {q : ℚ} (hq : toRat? x = some q)
    (hpole : ∀ m : ℕ, q ≠ -(m : ℚ)) :
    RoundsTo FloatFormat.e5m2fnuz .nearest (FloatLib.Numerics.lgamma q)
      (decide (FloatLib.Numerics.lgamma q < 0))
      (through FloatFormat.e5m2fnuz FloatFormat.binary32 (fun y => lgamma y) x) :=
  through_lgamma_roundsTo (by decide) (by decide) (by decide) hq hpole
    (by rw [lgamma_checks_e5m2fnuz.2]; exact not_mem_poleWords hq hpole)
    (by rw [lgamma_checks_e5m2fnuz.1]; exact List.not_mem_nil)


/-! ## The digamma function -/

/-- `digamma` through binary32 at every word of E4M3: a true flag, and outside the pole words a
finite result that passes the single-rounding check. -/
theorem digamma_checks_e4m3 :
    throughCheckedFailures FloatFormat.e4m3 FloatFormat.binary32
        (fun y => digammaChecked y) = [] ∧
      throughNonfinite FloatFormat.e4m3 FloatFormat.binary32 (fun y => digammaChecked y) =
        poleWords FloatFormat.e4m3 := by
  decide +kernel

/-- `digamma` through binary32 at every word of E5M2: a true flag, and outside the pole words a
finite result that passes the single-rounding check. -/
theorem digamma_checks_e5m2 :
    throughCheckedFailures FloatFormat.e5m2 FloatFormat.binary32
        (fun y => digammaChecked y) = [] ∧
      throughNonfinite FloatFormat.e5m2 FloatFormat.binary32 (fun y => digammaChecked y) =
        poleWords FloatFormat.e5m2 := by
  decide +kernel

/-- `digamma` through binary32 at every word of E4M3FNUZ: a true flag, and outside the pole words a
finite result that passes the single-rounding check. -/
theorem digamma_checks_e4m3fnuz :
    throughCheckedFailures FloatFormat.e4m3fnuz FloatFormat.binary32
        (fun y => digammaChecked y) = [] ∧
      throughNonfinite FloatFormat.e4m3fnuz FloatFormat.binary32 (fun y => digammaChecked y) =
        poleWords FloatFormat.e4m3fnuz := by
  decide +kernel

/-- `digamma` through binary32 at every word of E5M2FNUZ: a true flag, and outside the pole words a
finite result that passes the single-rounding check. -/
theorem digamma_checks_e5m2fnuz :
    throughCheckedFailures FloatFormat.e5m2fnuz FloatFormat.binary32
        (fun y => digammaChecked y) = [] ∧
      throughNonfinite FloatFormat.e5m2fnuz FloatFormat.binary32 (fun y => digammaChecked y) =
        poleWords FloatFormat.e5m2fnuz := by
  decide +kernel

/-- In E4M3, `digamma` computed in binary32 and rounded back is `ψ q` rounded once, at every
finite argument that is not zero or a negative integer. -/
theorem digamma_e4m3 {x : Model FloatFormat.e4m3} {q : ℚ} (hq : toRat? x = some q)
    (hpole : ∀ m : ℕ, q ≠ -(m : ℚ)) :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.digamma q)
      (decide (FloatLib.Numerics.digamma q < 0))
      (through FloatFormat.e4m3 FloatFormat.binary32 (fun y => digamma y) x) :=
  through_digamma_roundsTo (by decide) (by decide) (by decide) hq hpole
    (throughChecked_of_not_mem
      (by rw [digamma_checks_e4m3.2]; exact not_mem_poleWords hq hpole)
      (by rw [digamma_checks_e4m3.1]; exact List.not_mem_nil))

/-- In E5M2, `digamma` computed in binary32 and rounded back is `ψ q` rounded once, at every
finite argument that is not zero or a negative integer. -/
theorem digamma_e5m2 {x : Model FloatFormat.e5m2} {q : ℚ} (hq : toRat? x = some q)
    (hpole : ∀ m : ℕ, q ≠ -(m : ℚ)) :
    RoundsTo FloatFormat.e5m2 .nearest (FloatLib.Numerics.digamma q)
      (decide (FloatLib.Numerics.digamma q < 0))
      (through FloatFormat.e5m2 FloatFormat.binary32 (fun y => digamma y) x) :=
  through_digamma_roundsTo (by decide) (by decide) (by decide) hq hpole
    (throughChecked_of_not_mem
      (by rw [digamma_checks_e5m2.2]; exact not_mem_poleWords hq hpole)
      (by rw [digamma_checks_e5m2.1]; exact List.not_mem_nil))

/-- In E4M3FNUZ, `digamma` computed in binary32 and rounded back is `ψ q` rounded once, at every
finite argument that is not zero or a negative integer. -/
theorem digamma_e4m3fnuz {x : Model FloatFormat.e4m3fnuz} {q : ℚ} (hq : toRat? x = some q)
    (hpole : ∀ m : ℕ, q ≠ -(m : ℚ)) :
    RoundsTo FloatFormat.e4m3fnuz .nearest (FloatLib.Numerics.digamma q)
      (decide (FloatLib.Numerics.digamma q < 0))
      (through FloatFormat.e4m3fnuz FloatFormat.binary32 (fun y => digamma y) x) :=
  through_digamma_roundsTo (by decide) (by decide) (by decide) hq hpole
    (throughChecked_of_not_mem
      (by rw [digamma_checks_e4m3fnuz.2]; exact not_mem_poleWords hq hpole)
      (by rw [digamma_checks_e4m3fnuz.1]; exact List.not_mem_nil))

/-- In E5M2FNUZ, `digamma` computed in binary32 and rounded back is `ψ q` rounded once, at every
finite argument that is not zero or a negative integer. -/
theorem digamma_e5m2fnuz {x : Model FloatFormat.e5m2fnuz} {q : ℚ} (hq : toRat? x = some q)
    (hpole : ∀ m : ℕ, q ≠ -(m : ℚ)) :
    RoundsTo FloatFormat.e5m2fnuz .nearest (FloatLib.Numerics.digamma q)
      (decide (FloatLib.Numerics.digamma q < 0))
      (through FloatFormat.e5m2fnuz FloatFormat.binary32 (fun y => digamma y) x) :=
  through_digamma_roundsTo (by decide) (by decide) (by decide) hq hpole
    (throughChecked_of_not_mem
      (by rw [digamma_checks_e5m2fnuz.2]; exact not_mem_poleWords hq hpole)
      (by rw [digamma_checks_e5m2fnuz.1]; exact List.not_mem_nil))

-- The theorems rest on the three standard axioms only.
run_cmd do
  for name in [``through_lgamma_roundsTo, ``LimitRounding.through_unary_roundsTo,
      ``isFinite_of_not_mem_throughNonfinite, ``lgamma_checks_e4m3, ``lgamma_checks_e5m2,
      ``lgamma_checks_e4m3fnuz, ``lgamma_checks_e5m2fnuz, ``lgamma_e4m3, ``lgamma_e5m2,
      ``lgamma_e4m3fnuz, ``lgamma_e5m2fnuz, ``through_digamma_roundsTo, ``digamma_checks_e4m3,
      ``digamma_checks_e5m2, ``digamma_checks_e4m3fnuz, ``digamma_checks_e5m2fnuz,
      ``digamma_e4m3, ``digamma_e5m2, ``digamma_e4m3fnuz, ``digamma_e5m2fnuz] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Exhaustive.GammaThrough
