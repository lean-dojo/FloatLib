/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Limit.Through
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.IncompleteGamma
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.IncompleteGammaGrad
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.RandomGammaGrad

/-!
# The incomplete gamma functions of a narrow format, through a wider one

An 8-bit format takes `igamma` and `igammac` from a wider IEEE format: convert the two
arguments, apply the function there, round the result back. `through_igamma_roundsTo` and
`through_igammac_roundsTo` say that the result is the real function rounded once, at finite
arguments `a > 0` and `x ≥ 0` that pass the check `Model.throughChecked₂`: the wide result is
certified and finite, and it passes the single-rounding check. They are instances of
`LimitRounding.through_binary_roundsTo_of_throughChecked₂`. `through_igammaGradA_roundsTo` is
the same for the derivative `Model.igammaGradA` in the first argument, and
`through_randomGammaGrad_roundsTo` for the derivative `Model.randomGammaGrad` of a gamma sample
in its shape parameter.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Numerics

variable {narrow wide : FloatFormat}

/--
**`igamma` through a wider format is `P (a, x)` rounded once.** For an IEEE format `wide` that
extends `narrow`, a narrow format whose overflow word is not finite, and finite arguments with
the exact values `p > 0` and `q ≥ 0` that pass `throughChecked₂`: `Model.igamma` of `wide` at
the converted arguments, rounded to `narrow`, meets the contract of one rounding of
`Numerics.igamma p q` to nearest even.
-/
theorem through_igamma_roundsTo (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) (hext : narrow.Extends wide) {a x : Model narrow}
    {p q : ℚ} (ha : toRat? a = some p) (hx : toRat? x = some q) (hp : 0 < p) (hq : 0 ≤ q)
    (hcheck : throughChecked₂ narrow wide (fun u v => igammaChecked u v) a x = true) :
    RoundsTo narrow .nearest (Numerics.igamma p q) false
      (through₂ narrow wide (fun u v => igamma u v) a x) := by
  have hreal : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hqreal : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h := LimitRounding.through_binary_roundsTo_of_throughChecked₂ (rule := igammaRule) hwide
    hnarrow hext ha hx (fun sa sx => igammaRule_denotes sa sx hp hq)
    (Or.inr fun sa sx => zeroSign_igammaRule sa sx hp hq) hcheck
  rwa [decide_eq_false (not_lt.mpr (Numerics.igamma_nonneg hreal hqreal))] at h

/--
**`igammac` through a wider format is `Q (a, x)` rounded once.** For an IEEE format `wide` that
extends `narrow`, a narrow format whose overflow word is not finite, and finite arguments with
the exact values `p > 0` and `q ≥ 0` that pass `throughChecked₂`: `Model.igammac` of `wide` at
the converted arguments, rounded to `narrow`, meets the contract of one rounding of
`Numerics.igammac p q` to nearest even.
-/
theorem through_igammac_roundsTo (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) (hext : narrow.Extends wide) {a x : Model narrow}
    {p q : ℚ} (ha : toRat? a = some p) (hx : toRat? x = some q) (hp : 0 < p) (hq : 0 ≤ q)
    (hcheck : throughChecked₂ narrow wide (fun u v => igammacChecked u v) a x = true) :
    RoundsTo narrow .nearest (Numerics.igammac p q) false
      (through₂ narrow wide (fun u v => igammac u v) a x) := by
  have hreal : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hqreal : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hpositive := Numerics.igammac_pos hreal hqreal
  have h := LimitRounding.through_binary_roundsTo_of_throughChecked₂ (rule := igammacRule)
    hwide hnarrow hext ha hx (fun sa sx => igammacRule_denotes sa sx hp hq)
    (Or.inl hpositive.ne') hcheck
  rwa [decide_eq_false (not_lt.mpr hpositive.le)] at h

/--
**`igammaGradA` through a wider format is `∂P / ∂a` rounded once.** For an IEEE format `wide`
that extends `narrow`, a narrow format whose overflow word is not finite, and finite arguments
with the exact values `p > 0` and `q ≥ 0` that pass `throughChecked₂`: `Model.igammaGradA` of
`wide` at the converted arguments, rounded to `narrow`, meets the contract of one rounding of
`Numerics.igammaGradA p q` to nearest even.
-/
theorem through_igammaGradA_roundsTo (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) (hext : narrow.Extends wide) {a x : Model narrow}
    {p q : ℚ} (ha : toRat? a = some p) (hx : toRat? x = some q) (hp : 0 < p) (hq : 0 ≤ q)
    (hcheck : throughChecked₂ narrow wide (fun u v => igammaGradAChecked u v) a x = true) :
    RoundsTo narrow .nearest (Numerics.igammaGradA p q)
      (decide (Numerics.igammaGradA p q < 0))
      (through₂ narrow wide (fun u v => igammaGradA u v) a x) :=
  LimitRounding.through_binary_roundsTo_of_throughChecked₂ (rule := igammaGradARule) hwide
    hnarrow hext ha hx (fun sa sx => igammaGradARule_denotes sa sx hp hq)
    (Or.inr fun sa sx => zeroSign_igammaGradARule sa sx hp hq) hcheck

/--
**`randomGammaGrad` through a wider format is the real result rounded once.** For an IEEE
format `wide` that extends `narrow`, a narrow format whose overflow word is not finite, and
finite arguments with the exact values `p > 0` and `q ≥ 0` that pass `throughChecked₂`:
`Model.randomGammaGrad` of `wide` at the converted arguments, rounded to `narrow`, meets the
contract of one rounding of `Numerics.randomGammaGrad p q` to nearest even.
-/
theorem through_randomGammaGrad_roundsTo (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) (hext : narrow.Extends wide) {a x : Model narrow}
    {p q : ℚ} (ha : toRat? a = some p) (hx : toRat? x = some q) (hp : 0 < p) (hq : 0 ≤ q)
    (hcheck : throughChecked₂ narrow wide (fun u v => randomGammaGradChecked u v) a x = true) :
    RoundsTo narrow .nearest (Numerics.randomGammaGrad p q)
      (decide (Numerics.randomGammaGrad p q < 0))
      (through₂ narrow wide (fun u v => randomGammaGrad u v) a x) :=
  LimitRounding.through_binary_roundsTo_of_throughChecked₂ (rule := randomGammaGradRule) hwide
    hnarrow hext ha hx (fun sa sx => randomGammaGradRule_denotes sa sx hp hq)
    (Or.inr fun sa sx => zeroSign_randomGammaGradRule sa sx hp hq) hcheck

end Model
end FloatLib.Floats.Formats.BinaryInterchange
