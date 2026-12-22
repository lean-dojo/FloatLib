/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Limit.Through
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Erf
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.ErfInv
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Erfcx
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Ndtr
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Ndtri

/-!
# The error function of a narrow format, through a wider one

An 8-bit format takes `erf` and `erfc` from a wider IEEE format: convert the argument, apply
`Model.erf` or `Model.erfc` there, round the result back. `through_erf_roundsTo` and
`through_erfc_roundsTo` say that the result is the real function rounded once, at every finite
argument (for `erf` other than a zero) whose word `Model.throughCheckedFailures` does not list. For
an 8-bit format the list is evaluated in Lean's kernel, so the two statements are checked at every
word. They are instances of `LimitRounding.through_unary_roundsTo`.

`through_erfInv_roundsTo` is the same for `Model.erfInv`, at a nonzero argument of magnitude
below one that passes the check `Model.throughChecked`, `through_ndtr_roundsTo` for
`Model.ndtr` at every finite argument that the list does not hold, `through_ndtri_roundsTo`
for `Model.ndtri` at an argument strictly between zero and one that passes the check, and
`through_erfcx_roundsTo` for `Model.erfcx` at a finite argument that passes it.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Numerics

variable {narrow wide : FloatFormat}

/--
**`erf` through a wider format is `erf` rounded once.** For an IEEE format `wide` that extends
`narrow`, a narrow format whose overflow word is not finite, and a finite nonzero argument with
the exact value `q` whose word `throughCheckedFailures` does not list: `Model.erf` of `wide` at
the converted argument, rounded to `narrow`, meets the contract of one rounding of `erf q` to
nearest even, with the sign of the argument.
-/
theorem through_erf_roundsTo (hwide : wide.isIEEE = true) (hnarrow : narrow.encoding ≠ .finite)
    (hext : narrow.Extends wide) {x : Model narrow} {q : ℚ} (hq : toRat? x = some q)
    (hne : q ≠ 0)
    (hx : x.toNatBits ∉ throughCheckedFailures narrow wide fun y => erfChecked y) :
    RoundsTo narrow .nearest (Numerics.erf q) (decide (q < 0))
      (through narrow wide (fun y => erf y) x) := by
  have hvalue : Numerics.erf (q : ℝ) ≠ 0 := fun hzero =>
    hne (by exact_mod_cast Numerics.erf_eq_zero_iff.mp hzero)
  have hfinite := isFinite_erf (cast narrow wide x) hwide
    (isFinite_cast_of_extends hext hwide .nearest (Algebraic.isFinite_of_toRat?_eq_some hq))
  have h := LimitRounding.through_unary_roundsTo hwide hnarrow hext hq
    (fun negative => erfRule_denotes negative q) (Or.inl hvalue) hfinite hx
  have hsign : decide (Numerics.erf (q : ℝ) < 0) = decide (q < 0) := by
    rw [decide_eq_decide, Numerics.erf_neg_iff]
    exact_mod_cast Iff.rfl
  rwa [hsign] at h

/--
**`erfc` through a wider format is `erfc` rounded once.** For an IEEE format `wide` that extends
`narrow` and holds two, a narrow format whose overflow word is not finite, and a finite argument
with the exact value `q` whose word `throughCheckedFailures` does not list: `Model.erfc` of
`wide` at the converted argument, rounded to `narrow`, meets the contract of one rounding of
`erfc q` to nearest even.
-/
theorem through_erfc_roundsTo (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) (hext : narrow.Extends wide)
    (hrange : 2 ≤ toReal (posMaxFinite wide)) {x : Model narrow} {q : ℚ}
    (hq : toRat? x = some q)
    (hx : x.toNatBits ∉ throughCheckedFailures narrow wide fun y => erfcChecked y) :
    RoundsTo narrow .nearest (Numerics.erfc q) false
      (through narrow wide (fun y => erfc y) x) := by
  have hpos := Numerics.erfc_pos (q : ℝ)
  have hfinite := isFinite_erfc (cast narrow wide x) hwide
    (isFinite_cast_of_extends hext hwide .nearest (Algebraic.isFinite_of_toRat?_eq_some hq))
    hrange
  have h := LimitRounding.through_unary_roundsTo hwide hnarrow hext hq
    (fun negative => erfcRule_denotes negative q) (Or.inl hpos.ne') hfinite hx
  rwa [decide_eq_false (not_lt.mpr hpos.le)] at h

/--
**`erfInv` through a wider format is `erfInv` rounded once.** For an IEEE format `wide` that
extends `narrow`, a narrow format whose overflow word is not finite, and a finite nonzero
argument with the exact value `q` of magnitude below one that passes `throughChecked`:
`Model.erfInv` of `wide` at the converted argument, rounded to `narrow`, meets the contract of
one rounding of `Numerics.erfInv q` to nearest even, with the sign of the argument.
-/
theorem through_erfInv_roundsTo (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) (hext : narrow.Extends wide) {x : Model narrow}
    {q : ℚ} (hq : toRat? x = some q) (hne : q ≠ 0) (hmagnitude : |q| < 1)
    (hcheck : throughChecked narrow wide (fun y => erfInvChecked y) x = true) :
    RoundsTo narrow .nearest (Numerics.erfInv q) (decide (q < 0))
      (through narrow wide (fun y => erfInv y) x) := by
  have hreal : |(q : ℝ)| < 1 := by
    have h := Rat.cast_lt (K := ℝ).mpr hmagnitude
    push_cast at h
    exact h
  have hvalue : Numerics.erfInv (q : ℝ) ≠ 0 := fun hzero =>
    hne (by exact_mod_cast (Numerics.erfInv_eq_zero_iff hreal).mp hzero)
  have h := LimitRounding.through_unary_roundsTo_of_throughChecked (rule := erfInvRule) hwide
    hnarrow hext hq (fun negative => erfInvRule_denotes negative hmagnitude) (Or.inl hvalue)
    hcheck
  have hsign : decide (Numerics.erfInv (q : ℝ) < 0) = decide (q < 0) := by
    rw [decide_eq_decide, Numerics.erfInv_neg_iff hreal]
    exact_mod_cast Iff.rfl
  rwa [hsign] at h

/--
**`erfcx` through a wider format is `erfcx` rounded once.** For an IEEE format `wide` that
extends `narrow`, a narrow format whose overflow word is not finite, and a finite argument with
the exact value `q` that passes `throughChecked`: `Model.erfcx` of `wide` at the converted
argument, rounded to `narrow`, meets the contract of one rounding of `erfcx q` to nearest even.
-/
theorem through_erfcx_roundsTo (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) (hext : narrow.Extends wide) {x : Model narrow}
    {q : ℚ} (hq : toRat? x = some q)
    (hcheck : throughChecked narrow wide (fun y => erfcxChecked y) x = true) :
    RoundsTo narrow .nearest (Numerics.erfcx q) false
      (through narrow wide (fun y => erfcx y) x) := by
  have hpos := Numerics.erfcx_pos (q : ℝ)
  have h := LimitRounding.through_unary_roundsTo_of_throughChecked (rule := erfcxRule) hwide
    hnarrow hext hq (fun negative => erfcxRule_denotes negative q) (Or.inl hpos.ne') hcheck
  rwa [decide_eq_false (not_lt.mpr hpos.le)] at h

/--
**`ndtr` through a wider format is `ndtr` rounded once.** For an IEEE format `wide` that extends
`narrow`, a narrow format whose overflow word is not finite, and a finite argument with the
exact value `q` whose word `throughCheckedFailures` does not list: `Model.ndtr` of `wide` at the
converted argument, rounded to `narrow`, meets the contract of one rounding of `ndtr q` to
nearest even.
-/
theorem through_ndtr_roundsTo (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) (hext : narrow.Extends wide) {x : Model narrow}
    {q : ℚ} (hq : toRat? x = some q)
    (hx : x.toNatBits ∉ throughCheckedFailures narrow wide fun y => ndtrChecked y) :
    RoundsTo narrow .nearest (Numerics.ndtr q) false
      (through narrow wide (fun y => ndtr y) x) := by
  have hpos := Numerics.ndtr_pos (q : ℝ)
  have hfinite := isFinite_ndtr (cast narrow wide x) hwide
    (isFinite_cast_of_extends hext hwide .nearest (Algebraic.isFinite_of_toRat?_eq_some hq))
  have h := LimitRounding.through_unary_roundsTo hwide hnarrow hext hq
    (fun negative => ndtrRule_denotes negative q) (Or.inl hpos.ne') hfinite hx
  rwa [decide_eq_false (not_lt.mpr hpos.le)] at h

/--
**`ndtri` through a wider format is `ndtri` rounded once.** For an IEEE format `wide` that
extends `narrow`, a narrow format whose overflow word is not finite, and a finite argument with
the exact value `q` strictly between zero and one that passes `throughChecked`: `Model.ndtri` of
`wide` at the converted argument, rounded to `narrow`, meets the contract of one rounding of
`Numerics.ndtri q` to nearest even. The result is negative below a half, and `+0` at a half.
-/
theorem through_ndtri_roundsTo (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) (hext : narrow.Extends wide) {x : Model narrow}
    {q : ℚ} (hq : toRat? x = some q) (h0 : 0 < q) (h1 : q < 1)
    (hcheck : throughChecked narrow wide (fun y => ndtriChecked y) x = true) :
    RoundsTo narrow .nearest (Numerics.ndtri q) (decide (q < 1 / 2))
      (through narrow wide (fun y => ndtri y) x) := by
  have hreal0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast h0
  have hreal1 : (q : ℝ) < 1 := by exact_mod_cast h1
  have hzero : Numerics.ndtri (q : ℝ) ≠ 0 ∨
      ∀ negative, (ndtriRule (.finite negative q)).zeroSign = false := by
    by_cases hhalf : q = 1 / 2
    · exact Or.inr fun negative => by simp [ndtriRule, hhalf, LimitRounding.Rule.zeroSign]
    · refine Or.inl fun hvalue => hhalf ?_
      have hreal := (Numerics.ndtri_eq_zero_iff hreal0 hreal1).mp hvalue
      have hcast : ((q : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by
        rw [hreal]
        norm_num
      exact Rat.cast_injective hcast
  have h := LimitRounding.through_unary_roundsTo_of_throughChecked (rule := ndtriRule) hwide
    hnarrow hext hq (fun negative => ndtriRule_denotes negative h0 h1) hzero hcheck
  have hsign : decide (Numerics.ndtri (q : ℝ) < 0) = decide (q < 1 / 2) := by
    rw [decide_eq_decide, Numerics.ndtri_neg_iff hreal0 hreal1]
    constructor
    · intro hlt
      have hcast : ((q : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := by
        push_cast
        exact hlt
      exact Rat.cast_lt.mp hcast
    · intro hlt
      have hcast := Rat.cast_lt (K := ℝ).mpr hlt
      push_cast at hcast
      exact hcast
  rwa [hsign] at h

end Model
end FloatLib.Floats.Formats.BinaryInterchange
