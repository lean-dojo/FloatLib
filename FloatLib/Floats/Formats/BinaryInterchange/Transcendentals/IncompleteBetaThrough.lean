/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Limit.Through
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.IncompleteBeta

/-!
# The incomplete beta function of a narrow format, through a wider one

An 8-bit format takes `betainc` from a wider IEEE format: convert the three arguments, apply
the function there, round the result back. `through_betainc_roundsTo` says that the result is
the real function rounded once, at finite arguments `a > 0`, `b > 0` and `0 ≤ x ≤ 1` that pass
the check `Model.throughChecked₃`: the wide result is certified and finite, and it passes the
single-rounding check. It is an instance of
`LimitRounding.through_ternary_roundsTo_of_throughChecked₃`.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Numerics

variable {narrow wide : FloatFormat}

/--
**`betainc` through a wider format is `I_x (a, b)` rounded once.** For an IEEE format `wide`
that extends `narrow`, a narrow format whose overflow word is not finite, and finite arguments
with the exact values `p > 0`, `q > 0` and `0 ≤ r ≤ 1` that pass `throughChecked₃`:
`Model.betainc` of `wide` at the converted arguments, rounded to `narrow`, meets the contract of
one rounding of `Numerics.betainc p q r` to nearest even.
-/
theorem through_betainc_roundsTo (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) (hext : narrow.Extends wide) {a b x : Model narrow}
    {p q r : ℚ} (ha : toRat? a = some p) (hb : toRat? b = some q) (hx : toRat? x = some r)
    (hp : 0 < p) (hq : 0 < q) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hcheck : throughChecked₃ narrow wide (fun u v w => betaincChecked u v w) a b x = true) :
    RoundsTo narrow .nearest (Numerics.betainc p q r) false
      (through₃ narrow wide (fun u v w => betainc u v w) a b x) := by
  have hnonneg := Numerics.betainc_nonneg (a := (p : ℝ)) (b := (q : ℝ)) (x := (r : ℝ))
    (by exact_mod_cast hp) (by exact_mod_cast hq) (by exact_mod_cast hr0)
    (by exact_mod_cast hr1)
  have h := LimitRounding.through_ternary_roundsTo_of_throughChecked₃ (rule := betaincRule)
    hwide hnarrow hext ha hb hx (fun sa sb sx => betaincRule_denotes sa sb sx hp hq hr0 hr1)
    (Or.inr fun sa sb sx => zeroSign_betaincRule sa sb sx hp hq hr0 hr1) hcheck
  rwa [decide_eq_false (not_lt.mpr hnonneg)] at h

end Model
end FloatLib.Floats.Formats.BinaryInterchange
