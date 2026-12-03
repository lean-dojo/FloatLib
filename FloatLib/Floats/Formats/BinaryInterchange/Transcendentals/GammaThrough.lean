/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Limit.Through
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Polygamma
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Zeta

/-!
# The logarithm of the gamma function and the digamma function of a narrow format

An 8-bit format takes `lgamma` from a wider IEEE format: convert the argument, apply
`Model.lgamma` there, round the result back. `through_lgamma_roundsTo` says that the result is
`log |Γ x|` rounded once, at every finite argument that is not zero or a negative integer and
whose word neither `Model.throughCheckedFailures` nor `Model.throughNonfinite` lists. For an
8-bit format Lean's kernel evaluates both lists, so the statement is checked at every word. It
is an instance of `LimitRounding.through_unary_roundsTo`. `through_digamma_roundsTo` is the same
for `Model.digamma` and `through_polygamma_roundsTo` for `Model.polygamma` of every order, at an
argument that passes `Model.throughChecked`, and `through_zeta_roundsTo` for `Model.zeta` at a
pair `s > 1`, `q > 0` that passes `Model.throughChecked₂`.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Numerics

variable {narrow wide : FloatFormat}

/--
**`lgamma` through a wider format is `log |Γ x|` rounded once.** For an IEEE format `wide` that
extends `narrow`, a narrow format whose overflow word is not finite, and a finite argument with
the exact value `q` that is not zero or a negative integer: when the wide result is finite and
certified and passes the single-rounding check, which is to say that neither list holds the word
of the argument, `Model.lgamma` of `wide` at the converted argument, rounded to `narrow`, meets
the contract of one rounding of `Numerics.lgamma q` to nearest even.
-/
theorem through_lgamma_roundsTo (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) (hext : narrow.Extends wide) {x : Model narrow}
    {q : ℚ} (hq : toRat? x = some q) (hpole : ∀ m : ℕ, q ≠ -(m : ℚ))
    (hfinite : x.toNatBits ∉ throughNonfinite narrow wide fun y => lgammaChecked y)
    (hx : x.toNatBits ∉ throughCheckedFailures narrow wide fun y => lgammaChecked y) :
    RoundsTo narrow .nearest (Numerics.lgamma q) (decide (Numerics.lgamma q < 0))
      (through narrow wide (fun y => lgamma y) x) := by
  have hwideFinite := isFinite_of_not_mem_throughNonfinite hfinite
  exact LimitRounding.through_unary_roundsTo (rule := lgammaRule) hwide hnarrow hext hq
    (fun negative => lgammaRule_denotes negative hpole)
    (Or.inr fun negative => zeroSign_lgammaRule negative q) hwideFinite hx

/--
**`digamma` through a wider format is `ψ x` rounded once.** For an IEEE format `wide` that
extends `narrow`, a narrow format whose overflow word is not finite, and a finite argument with
the exact value `q` that is not zero or a negative integer and that passes `throughChecked`:
`Model.digamma` of `wide` at the converted argument, rounded to `narrow`, meets the contract of
one rounding of `Numerics.digamma q` to nearest even.
-/
theorem through_digamma_roundsTo (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) (hext : narrow.Extends wide) {x : Model narrow}
    {q : ℚ} (hq : toRat? x = some q) (hpole : ∀ m : ℕ, q ≠ -(m : ℚ))
    (hcheck : throughChecked narrow wide (fun y => digammaChecked y) x = true) :
    RoundsTo narrow .nearest (Numerics.digamma q) (decide (Numerics.digamma q < 0))
      (through narrow wide (fun y => digamma y) x) :=
  LimitRounding.through_unary_roundsTo_of_throughChecked (rule := digammaRule) hwide hnarrow
    hext hq (fun negative => digammaRule_denotes negative hpole)
    (Or.inr fun negative => zeroSign_digammaRule negative hpole) hcheck

/--
**`polygamma` through a wider format is `ψ⁽ⁿ⁾ x` rounded once.** For an IEEE format `wide` that
extends `narrow`, a narrow format whose overflow word is not finite, every order `n`, and a
finite argument with the exact value `q` that is not zero or a negative integer and that passes
`throughChecked`: `Model.polygamma n` of `wide` at the converted argument, rounded to `narrow`,
meets the contract of one rounding of `Numerics.polygamma n q` to nearest even.
-/
theorem through_polygamma_roundsTo (order : ℕ) (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) (hext : narrow.Extends wide) {x : Model narrow}
    {q : ℚ} (hq : toRat? x = some q) (hpole : ∀ m : ℕ, q ≠ -(m : ℚ))
    (hcheck : throughChecked narrow wide (fun y => polygammaChecked order y) x = true) :
    RoundsTo narrow .nearest (Numerics.polygamma order q)
      (decide (Numerics.polygamma order q < 0))
      (through narrow wide (fun y => polygamma order y) x) :=
  LimitRounding.through_unary_roundsTo_of_throughChecked (rule := polygammaRule order) hwide
    hnarrow hext hq (fun negative => polygammaRule_denotes order negative hpole)
    (Or.inr fun negative => zeroSign_polygammaRule order negative hpole) hcheck

/--
**`zeta` through a wider format is `ζ (s, q)` rounded once.** For an IEEE format `wide` that
extends `narrow`, a narrow format whose overflow word is not finite, and finite arguments with
the exact values `u > 1` and `v > 0` that pass `throughChecked₂`: `Model.zeta` of `wide` at the
converted arguments, rounded to `narrow`, meets the contract of one rounding of
`Numerics.zeta u v` to nearest even.
-/
theorem through_zeta_roundsTo (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) (hext : narrow.Extends wide) {s q : Model narrow}
    {u v : ℚ} (hs : toRat? s = some u) (hq : toRat? q = some v) (hu : 1 < u) (hv : 0 < v)
    (hcheck : throughChecked₂ narrow wide (fun a b => zetaChecked a b) s q = true) :
    RoundsTo narrow .nearest (Numerics.zeta u v) false
      (through₂ narrow wide (fun a b => zeta a b) s q) := by
  have hureal : (1 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hvreal : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hpositive := Numerics.zeta_pos hureal hvreal
  have h := LimitRounding.through_binary_roundsTo_of_throughChecked₂ (rule := zetaRule) hwide
    hnarrow hext hs hq (fun ss sq => zetaRule_denotes ss sq hu hv) (Or.inl hpositive.ne') hcheck
  rwa [decide_eq_false (not_lt.mpr hpositive.le)] at h

end Model
end FloatLib.Floats.Formats.BinaryInterchange
