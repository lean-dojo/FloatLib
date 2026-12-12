/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Exact
public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.ThroughFunction
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Recommended.Proof -- shake: keep (public reexport)

/-!
# The recommended functions of a narrow format, through a wider one

Computing in a wider format and casting back can round twice. `UnaryFunction.through_apply`
gives a sufficient test for recovering the word obtained by rounding directly, for all 30 unary
functions; `Function.through_apply` specializes it to the 26 recommended entries. The wide format
must be IEEE and extend the narrow format; the narrow encoding cannot be `.finite`. At a finite
operand in the domain with nonzero real result and finite wide output, passing the neighbour
check makes both words satisfy the same single-rounding contract, which determines the word.

`Model.throughFailures` computes the words that fail the neighbour check, and Lean's kernel
evaluates it for a format with few words. A listed word can still round correctly when the wide
result is exact (`Model.cast_roundsTo_of_toReal_eq`): `exp2 (-10)` in E4M3 through binary32 is
one, since `2 ^ -10` is a midpoint of E4M3 that binary32 holds.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model
namespace Transcendentals.CorrectlyRounded

variable {narrow wide : FloatFormat}

/-- A conversion into an IEEE format that extends the source keeps the exact rational value of
a finite word. -/
theorem toRat?_cast_of_extends (hext : narrow.Extends wide) (hwide : wide.isIEEE = true)
    {x : Model narrow} {q : ℚ} (hq : toRat? x = some q) :
    toRat? (cast narrow wide x) = some q := by
  have hx : isFinite x = true := by
    rw [← Algebraic.toRat?_isSome_eq_isFinite, hq]
    rfl
  have hfinite := isFinite_cast_of_extends hext hwide .nearest hx
  obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp
    (by rw [Algebraic.toRat?_isSome_eq_isFinite, hfinite] : (toRat? (cast narrow wide x)).isSome)
  have hreal : (q' : ℝ) = q := by
    rw [← Algebraic.toReal_of_toRat?_eq_some hq', cast_exact_of_extends hext hwide .nearest hx,
      Algebraic.toReal_of_toRat?_eq_some hq]
  rw [hq', Rat.cast_injective hreal]

/--
**A unary function computed through a wider format is the function of the narrow
format.** For an IEEE format `wide` extending a `narrow` not encoded as `.finite`, a finite
argument with exact value `q` in the domain, a nonzero exact result, and a finite wide result, the
function of `wide` at the converted argument, rounded to `narrow`, is the function of `narrow`
at the argument, at every word that `throughFailures` does not list.
-/
theorem UnaryFunction.through_apply (function : UnaryFunction) (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) (hext : narrow.Extends wide) {x : Model narrow}
    {q : ℚ} (hq : toRat? x = some q) (hdomain : function.Domain q)
    (hne : function.real q ≠ 0)
    (hfinite : isFinite (function.apply (cast narrow wide x)).value = true)
    (hx : x.toNatBits ∉ throughFailures narrow wide fun y => (function.apply y).value) :
    through narrow wide (fun y => (function.apply y).value) x = (function.apply x).value := by
  have hwideContract : RoundsTo wide .nearest (function.real q) (decide (function.real q < 0))
      ((fun y => (function.apply y).value) (cast narrow wide x)) :=
    function.apply_roundsTo (mode := .nearest) (toRat?_cast_of_extends hext hwide hq) hdomain
      hne
  have hnarrowContract : RoundsTo narrow .nearest (function.real q)
      (decide (function.real q < 0)) (function.apply x).value :=
    function.apply_roundsTo (mode := .nearest) hq hdomain hne
  exact (through_roundsTo (f := fun y => (function.apply y).value) hwide hnarrow hwideContract
    hfinite hx).unique hnarrowContract

/--
**A recommended function computed through a wider format is the function of the narrow
format.** For an IEEE `wide` extending a `narrow` not encoded as `.finite`, a finite argument
of exact value `q` in the domain, a nonzero exact result, and a finite wide result: evaluating
in `wide` at the converted argument and rounding to `narrow` agrees with evaluating in `narrow`
at every word that `throughFailures` does not list.
-/
theorem Function.through_apply (function : Function) (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) (hext : narrow.Extends wide) {x : Model narrow}
    {q : ℚ} (hq : toRat? x = some q) (hdomain : function.Domain q)
    (hne : function.real q ≠ 0)
    (hfinite : isFinite (function.apply (cast narrow wide x)).value = true)
    (hx : x.toNatBits ∉ throughFailures narrow wide fun y => (function.apply y).value) :
    through narrow wide (fun y => (function.apply y).value) x = (function.apply x).value :=
  UnaryFunction.through_apply (.recommended function) hwide hnarrow hext hq hdomain hne hfinite hx

end Transcendentals.CorrectlyRounded
end FloatLib.Floats.Formats.BinaryInterchange.Model
