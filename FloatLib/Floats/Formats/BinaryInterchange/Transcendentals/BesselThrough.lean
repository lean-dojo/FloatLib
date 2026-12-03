/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Limit.Through
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Bessel

/-!
# The Bessel functions of a narrow format, through a wider one

An 8-bit format takes `J_n` and `I_n` from a wider IEEE format: convert the argument, apply
`Model.besselJ` or `Model.besselI` there, round the result back. `through_besselJ_roundsTo` and
`through_besselI_roundsTo` say that the result is the real function rounded once, at every
finite nonzero argument that passes `Model.throughChecked`: the wide result is certified and
finite, and it passes the single-rounding check. Lean's kernel evaluates the check at the words
of an 8-bit format. They are instances of `LimitRounding.through_unary_roundsTo_of_throughChecked`.
`through_besselIe_roundsTo` is the same for the scaled function `Model.besselIe`.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Numerics

variable {narrow wide : FloatFormat}

/--
**`J_n` through a wider format is `J_n` rounded once.** For an IEEE format `wide` that extends
`narrow`, a narrow format whose overflow word is not finite, and a finite argument with the
exact value `q ≠ 0` that passes `throughChecked`: `Model.besselJ` of `wide` at the converted
argument, rounded to `narrow`, meets the contract of one rounding of `Numerics.besselJ n q` to
nearest even.
-/
theorem through_besselJ_roundsTo (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) (hext : narrow.Extends wide) (order : ℕ)
    {x : Model narrow} {q : ℚ} (hq : toRat? x = some q) (hne : q ≠ 0)
    (hcheck : throughChecked narrow wide (fun y => besselJChecked order y) x = true) :
    RoundsTo narrow .nearest (Numerics.besselJ order q)
      (decide (Numerics.besselJ order q < 0))
      (through narrow wide (fun y => besselJ order y) x) :=
  LimitRounding.through_unary_roundsTo_of_throughChecked (rule := besselJRule order) hwide
    hnarrow hext hq (fun negative => besselJRule_denotes order negative q)
    (Or.inr fun negative => zeroSign_besselJRule order negative hne) hcheck

/--
**`I_n` through a wider format is `I_n` rounded once.** For an IEEE format `wide` that extends
`narrow`, a narrow format whose overflow word is not finite, and a finite argument with the
exact value `q ≠ 0` that passes `throughChecked`: `Model.besselI` of `wide` at the converted
argument, rounded to `narrow`, meets the contract of one rounding of `Numerics.besselI n q` to
nearest even, with the sign of `q ^ n`.
-/
theorem through_besselI_roundsTo (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) (hext : narrow.Extends wide) (order : ℕ)
    {x : Model narrow} {q : ℚ} (hq : toRat? x = some q) (hne : q ≠ 0)
    (hcheck : throughChecked narrow wide (fun y => besselIChecked order y) x = true) :
    RoundsTo narrow .nearest (Numerics.besselI order q)
      (decide (q < 0) && decide (order % 2 = 1))
      (through narrow wide (fun y => besselI order y) x) := by
  have h := LimitRounding.through_unary_roundsTo_of_throughChecked (rule := besselIRule order)
    hwide hnarrow hext hq (fun negative => besselIRule_denotes order negative q)
    (Or.inl (Enclosure.besselI_ne_zero order hne)) hcheck
  have hsign : decide (Numerics.besselI order (q : ℝ) < 0) =
      (decide (q < 0) && decide (order % 2 = 1)) := by
    rw [← Bool.decide_and, decide_eq_decide]
    exact Enclosure.besselI_neg_iff order q
  rwa [hsign] at h

/--
**The scaled function through a wider format is `exp (-|x|) I_n x` rounded once.** For an IEEE
format `wide` that extends `narrow`, a narrow format whose overflow word is not finite, and a
finite argument with the exact value `q ≠ 0` that passes `throughChecked`: `Model.besselIe` of
`wide` at the converted argument, rounded to `narrow`, meets the contract of one rounding of
`Numerics.besselIe n q` to nearest even, with the sign of `q ^ n`.
-/
theorem through_besselIe_roundsTo (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) (hext : narrow.Extends wide) (order : ℕ)
    {x : Model narrow} {q : ℚ} (hq : toRat? x = some q) (hne : q ≠ 0)
    (hcheck : throughChecked narrow wide (fun y => besselIeChecked order y) x = true) :
    RoundsTo narrow .nearest (Numerics.besselIe order q)
      (decide (q < 0) && decide (order % 2 = 1))
      (through narrow wide (fun y => besselIe order y) x) := by
  have h := LimitRounding.through_unary_roundsTo_of_throughChecked (rule := besselIeRule order)
    hwide hnarrow hext hq (fun negative => besselIeRule_denotes order negative q)
    (Or.inl (Enclosure.besselIe_ne_zero order hne)) hcheck
  have hsign : decide (Numerics.besselIe order (q : ℝ) < 0) =
      (decide (q < 0) && decide (order % 2 = 1)) := by
    rw [← Bool.decide_and, decide_eq_decide]
    exact Enclosure.besselIe_neg_iff order q
  rwa [hsign] at h

end Model
end FloatLib.Floats.Formats.BinaryInterchange
