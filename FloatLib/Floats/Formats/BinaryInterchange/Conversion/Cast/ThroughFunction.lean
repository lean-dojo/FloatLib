/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Adjacent
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.CopySign
public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Saturating

/-!
# A function of a narrow format computed through a wider one

A format with few words, an 8-bit one for example, often has no implementation of a function of
its own. `through narrow wide f` converts the argument to a wider format, applies a function `f`
of that format, and rounds the result back. The result is rounded twice. It is the exact value
rounded once whenever no rounding boundary of the narrow format lies between the exact value and
the wide result, and that can be checked on the wide result alone.

* `roundsAlike wide narrow lo hi` is the check for two wide words: they round to two zeros, or to
  the same word of the narrow format, which for a word that is not finite needs `lo` and `hi` of
  one sign. Then every real between them rounds as every wide word
  between them does (`cast_roundsTo_of_roundsAlike`), whatever produced that word: a correctly
  rounded function, or one with a proven error bound, with `lo` and `hi` the ends of its bound.
* `roundsOnce wide narrow y` is the check for a correctly rounded wide result `y`: its two
  neighbours are finite and round alike. The exact value lies between them
  (`toReal_nextDown_le_and_le_toReal_nextUp`), so the wide result rounded to the narrow format
  is the exact value rounded once (`cast_roundsTo_of_roundsOnce`).
* An exact wide result needs no check (`cast_roundsTo_of_toReal_eq`). This covers a result that
  lies on a rounding boundary of the narrow format, where the check fails.
* `throughFailures narrow wide f` lists the words of the narrow format at which the wide result
  is finite and fails the check. Lean's kernel evaluates it for a format with few words. At a
  word outside the list, if the wide result is finite and meets the wide contract `RoundsTo`,
  `through narrow wide f` meets the narrow contract of one rounding (`through_roundsTo`). With
  `RoundsTo.unique` it is then the same word as a correctly rounded function of the narrow
  format. The list alone says nothing about a word whose wide result is not finite.

* `throughChecked narrow wide f x` is the check at one argument for a wide function that returns
  a value and a certificate, as the functions of `LimitRounding` do: the wide value is certified
  and finite, and it passes the check. Then the value rounded to the narrow format meets the
  contract of one rounding (`through_roundsTo_of_throughChecked`).
* `throughCheckedFailures narrow wide f` lists the words at which the certificate is missing or
  a finite wide value fails the check, and `throughNonfinite narrow wide f` the words at which
  the wide value is not finite: a certified NaN or infinity is in the second list only. A word
  outside the first list with a finite wide value passes the check, and so does a word outside
  both lists (`throughChecked_of_isFinite_of_not_mem`, `throughChecked_of_not_mem`).
* `throughChecked₂ narrow wide f x y` is the check for a function of two arguments, at one pair
  of arguments, with the same consequence for `through₂`
  (`through₂_roundsTo_of_throughChecked₂`), and `throughChecked₃` for a function of three
  arguments (`through₃_roundsTo_of_throughChecked₃`).

This module transports a wide function that is already proved. The function `f` and its
contract, `RoundsTo wide .nearest t sign` at the converted argument or an error bound between
two wide words, are premises: the module supplies neither an implementation nor its accuracy.
The functions with an instance are the recommended functions of one argument
(`Function.through_apply` in `Transcendentals.Recommended.Through`) and every function of
`LimitRounding`, `erf` and `erfc` among them (`LimitRounding.through_unary_roundsTo` in
`Rounding.Limit.Through`).

The conclusions are stated as `RoundsTo narrow .nearest t sign _` for the exact value `t`, the
contract of FloatLib's correctly rounded functions, with the sign of the wide result for a zero.
The narrow format may have any encoding whose overflow word is not finite: an IEEE format, or
one without an infinity whose overflow word is its NaN. The wide format is an IEEE format. Both
conversions round to nearest even, and so does the wide function.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Floats.Formats FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics (binaryRadix)

variable {fmt narrow wide : FloatFormat}

/-! ## A finite result is in range -/

/-- To nearest even, in a format whose overflow word is not finite, a finite result that meets
the contract of one rounding is within the range and denotes the grid rounding. -/
theorem RoundsTo.toReal_of_isFinite (hfmt : fmt.encoding ≠ .finite) {x : ℝ} {sign : Bool}
    {result : Model fmt} (h : RoundsTo fmt .nearest x sign result)
    (hfinite : isFinite result = true) :
    |roundAt fmt x| ≤ toReal (posMaxFinite fmt) ∧ toReal result = roundAt fmt x := by
  by_cases hrange : |roundAt fmt x| ≤ toReal (posMaxFinite fmt)
  · exact ⟨hrange, (h.finite hrange).2⟩
  · have hresult := h.overflow (not_le.mp hrange)
    simp only [directedOverflow, IEEERoundingMode.overflowRoundsMagnitudeUp, ite_true]
      at hresult
    rw [hresult, isFinite_nativeOverflow_eq, decide_eq_true_eq] at hfinite
    exact absurd hfinite hfmt

/-! ## The check -/

/--
**The single-rounding check for two wide words.** `lo` and `hi` round to the same word of the
narrow format, or to two zeros. Two words that are not finite count only for `lo` and `hi` of
one sign, since a format without an infinity has one overflow word for both signs.
-/
def roundsAlike (wide narrow : FloatFormat) (lo hi : Model wide) : Bool :=
  (isZero (cast wide narrow lo) && isZero (cast wide narrow hi)) ||
    (decide (cast wide narrow lo = cast wide narrow hi) &&
      (isFinite (cast wide narrow lo) || signBit lo == signBit hi))

/--
**The single-rounding check at a correctly rounded wide word.** The two neighbours of `y` in the
wide format are finite and round alike in the narrow format.
-/
def roundsOnce (wide narrow : FloatFormat) (y : Model wide) : Bool :=
  isFinite (nextDown y) && isFinite (nextUp y) && roundsAlike wide narrow (nextDown y) (nextUp y)

/--
**Between two wide words that round alike, everything rounds alike.** For finite wide words
`lo ≤ y ≤ hi` that pass the check and a real `t` between `lo` and `hi`, the word `y` rounded to
the narrow format is `t` rounded once: it meets the contract of one rounding of `t`, with the
sign of `y`.
-/
theorem cast_roundsTo_of_roundsAlike (hnarrow : narrow.encoding ≠ .finite)
    {lo y hi : Model wide} {t : ℝ} (hlo : isFinite lo = true) (hy : isFinite y = true)
    (hhi : isFinite hi = true) (hloy : toReal lo ≤ toReal y) (hyhi : toReal y ≤ toReal hi)
    (hlot : toReal lo ≤ t) (hthi : t ≤ toReal hi)
    (hcheck : roundsAlike wide narrow lo hi = true) :
    RoundsTo narrow .nearest t (signBit y) (cast wide narrow y) := by
  have hcastLo := cast_roundsTo (dst := narrow) hlo
  have hcastHi := cast_roundsTo (dst := narrow) hhi
  have hcastY := cast_roundsTo (dst := narrow) hy
  -- Where the two ends round to one value, every point between them rounds to it.
  have hequal (h : roundAt narrow (toReal lo) = roundAt narrow (toReal hi)) :
      RoundsTo narrow .nearest t (signBit y) (cast wide narrow y) := by
    refine hcastY.of_roundAt_eq ?_
    have hword : roundAt narrow (toReal y) = roundAt narrow (toReal lo) :=
      le_antisymm ((roundAt_mono narrow hyhi .nearest).trans h.ge)
        (roundAt_mono narrow hloy .nearest)
    have hreal : roundAt narrow t = roundAt narrow (toReal lo) :=
      le_antisymm ((roundAt_mono narrow hthi .nearest).trans h.ge)
        (roundAt_mono narrow hlot .nearest)
    exact hword.trans hreal.symm
  have hfiniteCase (hfinLo : isFinite (cast wide narrow lo) = true)
      (hfinHi : isFinite (cast wide narrow hi) = true)
      (hvalue : toReal (cast wide narrow lo) = toReal (cast wide narrow hi)) :
      RoundsTo narrow .nearest t (signBit y) (cast wide narrow y) := by
    refine hequal ?_
    rw [← (hcastLo.toReal_of_isFinite hnarrow hfinLo).2,
      ← (hcastHi.toReal_of_isFinite hnarrow hfinHi).2, hvalue]
  unfold roundsAlike at hcheck
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
  rcases hcheck with ⟨hzeroLo, hzeroHi⟩ | ⟨hword, hsame⟩
  · exact hfiniteCase (isFinite_eq_true_of_isZero_eq_true _ hzeroLo)
      (isFinite_eq_true_of_isZero_eq_true _ hzeroHi)
      (by rw [toReal_eq_zero_of_isZero _ hzeroLo, toReal_eq_zero_of_isZero _ hzeroHi])
  · cases hfinLo : isFinite (cast wide narrow lo) with
    | true => exact hfiniteCase hfinLo (hword ▸ hfinLo) (by rw [hword])
    | false =>
        -- Both ends are beyond the range, on one side of zero, and so is everything between.
        have hsign : signBit lo = signBit hi := by simpa [hfinLo] using hsame
        have hbeyondLo : toReal (posMaxFinite narrow) < |roundAt narrow (toReal lo)| := by
          by_contra hrange
          rw [(hcastLo.finite (not_lt.mp hrange)).1] at hfinLo
          exact absurd hfinLo (by simp)
        have hbeyondHi : toReal (posMaxFinite narrow) < |roundAt narrow (toReal hi)| := by
          by_contra hrange
          have hfin := (hcastHi.finite (not_lt.mp hrange)).1
          rw [← hword, hfinLo] at hfin
          exact absurd hfin (by simp)
        have hbeyond (z : ℝ) (hloz : toReal lo ≤ z) (hzhi : z ≤ toReal hi) :
            toReal (posMaxFinite narrow) < |roundAt narrow z| := by
          cases hs : signBit lo with
          | false =>
              have hnonneg := roundAt_nonneg narrow (toReal_nonneg_of_signBit_eq_false hs)
              rw [abs_of_nonneg hnonneg] at hbeyondLo
              have hle := roundAt_mono narrow hloz .nearest
              exact hbeyondLo.trans_le ((le_abs_self _).trans' hle)
          | true =>
              have hnonpos := roundAt_nonpos narrow
                (toReal_nonpos_of_signBit_eq_true (hsign ▸ hs))
              rw [abs_of_nonpos hnonpos] at hbeyondHi
              have hle := roundAt_mono narrow hzhi .nearest
              exact hbeyondHi.trans_le ((neg_le_abs _).trans' (neg_le_neg hle))
        exact ⟨fun hrange => absurd hrange (not_le.mpr (hbeyond t hlot hthi)),
          fun _ => hcastY.overflow (hbeyond (toReal y) hloy hyhi), hcastY.signBit⟩

/-! ## A correctly rounded wide result -/

/--
A finite word of an IEEE format that denotes the rounding of a real `t`, in any direction, has
`t` between its two neighbours, where these are finite.
-/
theorem toReal_nextDown_le_and_le_toReal_nextUp (hwide : wide.isIEEE = true) {y : Model wide}
    {t : ℝ} {mode : IEEERoundingMode} (hy : isFinite y = true)
    (hdown : isFinite (nextDown y) = true) (hup : isFinite (nextUp y) = true)
    (hvalue : toReal y = roundAt wide t mode) :
    toReal (nextDown y) ≤ t ∧ t ≤ toReal (nextUp y) := by
  have hgrid := toReal_genericFormat_of_isFinite y hy
  have hbelow := toReal_nextDown_lt_toReal hwide hy hdown
  have habove := toReal_lt_toReal_nextUp hwide hy hup
  rw [toReal_nextDown hwide hy hdown] at hbelow ⊢
  rw [toReal_nextUp hwide hy hup] at habove ⊢
  rw [roundAt_eq_round] at hvalue
  constructor
  · by_contra hcontra
    have h := round_le_generic (roundingFunction mode) (genericRepresentable_pred hgrid)
      (not_le.mp hcontra).le
    rw [← hvalue] at h
    exact absurd h (not_le.mpr hbelow)
  · by_contra hcontra
    have h := generic_le_round (roundingFunction mode) (genericRepresentable_succ hgrid)
      (not_le.mp hcontra).le
    rw [← hvalue] at h
    exact absurd h (not_le.mpr habove)

/--
**A correctly rounded wide result, rounded to the narrow format, is the exact value rounded
once**, where the check passes: for a finite word `y` of an IEEE format that meets the contract
of one rounding of `t` to nearest even, and whose two neighbours round alike in the narrow
format, `cast wide narrow y` meets the contract of one rounding of `t` in the narrow format.
-/
theorem cast_roundsTo_of_roundsOnce (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) {y : Model wide} {t : ℝ} {sign : Bool}
    (hy : RoundsTo wide .nearest t sign y) (hfinite : isFinite y = true)
    (hcheck : roundsOnce wide narrow y = true) :
    RoundsTo narrow .nearest t sign (cast wide narrow y) := by
  unfold roundsOnce at hcheck
  simp only [Bool.and_eq_true] at hcheck
  obtain ⟨⟨hdown, hup⟩, halike⟩ := hcheck
  have hencoding : wide.encoding ≠ .finite := by
    rw [FloatFormat.encoding_eq_ieee_of_isIEEE wide hwide]
    exact fun h => nomatch h
  obtain ⟨hlot, hthi⟩ := toReal_nextDown_le_and_le_toReal_nextUp hwide hfinite hdown hup
    (hy.toReal_of_isFinite hencoding hfinite).2
  have h := cast_roundsTo_of_roundsAlike hnarrow hdown hfinite hup
    (toReal_nextDown_lt_toReal hwide hfinite hdown).le
    (toReal_lt_toReal_nextUp hwide hfinite hup).le hlot hthi halike
  rwa [hy.signBit_of_isIEEE hwide] at h

/-- An exact wide result, rounded to the narrow format, is the exact value rounded once. No
check is needed, also where the value lies on a rounding boundary of the narrow format. -/
theorem cast_roundsTo_of_toReal_eq {y : Model wide} {t : ℝ} (hy : isFinite y = true)
    (hexact : toReal y = t) : RoundsTo narrow .nearest t (signBit y) (cast wide narrow y) :=
  hexact ▸ cast_roundsTo hy

/-! ## The construction -/

/-- A function of one argument of the format `narrow`, computed in `wide`: convert the argument,
apply `f`, and round the result to `narrow`. -/
def through (narrow wide : FloatFormat) (f : Model wide → Model wide) (x : Model narrow) :
    Model narrow :=
  cast wide narrow (f (cast narrow wide x))

/-- A function of two arguments of the format `narrow`, computed in `wide`. -/
def through₂ (narrow wide : FloatFormat) (f : Model wide → Model wide → Model wide)
    (x y : Model narrow) : Model narrow :=
  cast wide narrow (f (cast narrow wide x) (cast narrow wide y))

/-- A function of three arguments of the format `narrow`, computed in `wide`. -/
def through₃ (narrow wide : FloatFormat)
    (f : Model wide → Model wide → Model wide → Model wide) (x y z : Model narrow) :
    Model narrow :=
  cast wide narrow (f (cast narrow wide x) (cast narrow wide y) (cast narrow wide z))

/--
The words of `narrow`, as natural numbers, at which `f` computed through `wide` gives a finite
wide result that fails the single-rounding check. Lean's kernel evaluates the list for a format
with few words.
-/
def throughFailures (narrow wide : FloatFormat) (f : Model wide → Model wide) : List Nat :=
  (List.range (2 ^ narrow.bitWidth)).filter fun word =>
    isFinite (f (cast narrow wide (ofNatBits word))) &&
      !roundsOnce wide narrow (f (cast narrow wide (ofNatBits word)))

/-- At a word of the narrow format that is not a listed failure, a finite wide result passes
the single-rounding check. -/
theorem roundsOnce_of_not_mem_throughFailures {f : Model wide → Model wide} {x : Model narrow}
    (hfinite : isFinite (f (cast narrow wide x)) = true)
    (hx : x.toNatBits ∉ throughFailures narrow wide f) :
    roundsOnce wide narrow (f (cast narrow wide x)) = true := by
  unfold throughFailures at hx
  simp only [List.mem_filter, List.mem_range, not_and] at hx
  have h := hx (toNatBits_lt_two_pow x)
  rw [ofNatBits_toNatBits] at h
  simpa [hfinite] using h

/--
**Through a wider format, rounded once, at every word but the listed ones.** For an IEEE format
`wide`, a narrow format whose overflow word is not finite, and a function `f` whose result at
the converted argument is finite and meets the contract of one rounding of `t` to nearest even,
`through narrow wide f x` meets the contract of one rounding of `t` in the narrow format at
every word `x` that `throughFailures` does not list.
-/
theorem through_roundsTo (hwide : wide.isIEEE = true) (hnarrow : narrow.encoding ≠ .finite)
    {f : Model wide → Model wide} {x : Model narrow} {t : ℝ} {sign : Bool}
    (hf : RoundsTo wide .nearest t sign (f (cast narrow wide x)))
    (hfinite : isFinite (f (cast narrow wide x)) = true)
    (hx : x.toNatBits ∉ throughFailures narrow wide f) :
    RoundsTo narrow .nearest t sign (through narrow wide f x) :=
  cast_roundsTo_of_roundsOnce hwide hnarrow hf hfinite
    (roundsOnce_of_not_mem_throughFailures hfinite hx)

/-! ## A wide function with a certificate -/

/--
The check of a function with a certificate at one argument of `narrow`: the wide value is
certified and finite, and it passes the single-rounding check.
-/
def throughChecked (narrow wide : FloatFormat) (f : Model wide → Model wide × Bool)
    (x : Model narrow) : Bool :=
  match f (cast narrow wide x) with
  | (value, certified) => certified && (isFinite value && roundsOnce wide narrow value)

/--
**Through a wider format, at one checked argument.** For an IEEE format `wide`, a narrow format
whose overflow word is not finite, and a function `f` that returns a value and a certificate
under which the value meets the contract of one rounding of `t` to nearest even: at an argument
`x` that passes `throughChecked`, the value rounded to the narrow format meets the contract of
one rounding of `t`.
-/
theorem through_roundsTo_of_throughChecked (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) {f : Model wide → Model wide × Bool}
    {x : Model narrow} {t : ℝ} {sign : Bool}
    (hf : (f (cast narrow wide x)).2 = true →
      RoundsTo wide .nearest t sign (f (cast narrow wide x)).1)
    (hcheck : throughChecked narrow wide f x = true) :
    RoundsTo narrow .nearest t sign (through narrow wide (fun y => (f y).1) x) := by
  unfold throughChecked at hcheck
  simp only [Bool.and_eq_true] at hcheck
  obtain ⟨hcertified, hfinite, honce⟩ := hcheck
  exact cast_roundsTo_of_roundsOnce hwide hnarrow (hf hcertified) hfinite honce

/--
The words of the narrow format at which a wide function with a certificate does not settle the
narrow result: the wide result has no certificate, or it is finite and fails the single-rounding
check. The function is evaluated once at each word.
-/
def throughCheckedFailures (narrow wide : FloatFormat) (f : Model wide → Model wide × Bool) :
    List Nat :=
  (List.range (2 ^ narrow.bitWidth)).filter fun word =>
    match f (cast narrow wide (ofNatBits word)) with
    | (value, certified) => !certified || (isFinite value && !roundsOnce wide narrow value)

/-- A word that `throughCheckedFailures` does not list, with a finite wide value, passes the
check at one argument. -/
theorem throughChecked_of_isFinite_of_not_mem {f : Model wide → Model wide × Bool}
    {x : Model narrow} (hfinite : isFinite (f (cast narrow wide x)).1 = true)
    (hx : x.toNatBits ∉ throughCheckedFailures narrow wide f) :
    throughChecked narrow wide f x = true := by
  unfold throughCheckedFailures at hx
  simp only [List.mem_filter, List.mem_range, not_and] at hx
  have h := hx (toNatBits_lt_two_pow x)
  rw [ofNatBits_toNatBits] at h
  unfold throughChecked
  rcases hpair : f (cast narrow wide x) with ⟨value, certified⟩
  rw [hpair] at h hfinite
  simp only [hfinite, Bool.true_and, Bool.or_eq_true, Bool.not_eq_true', not_or,
    Bool.not_eq_false, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2⟩

/--
The words of `narrow`, as natural numbers, at which the wide value of a function with a
certificate is not finite.
-/
def throughNonfinite (narrow wide : FloatFormat) (f : Model wide → Model wide × Bool) :
    List Nat :=
  (List.range (2 ^ narrow.bitWidth)).filter fun word =>
    !isFinite (f (cast narrow wide (ofNatBits word))).1

/-- At a word that `throughNonfinite` does not list, the wide value is finite. -/
theorem isFinite_of_not_mem_throughNonfinite {f : Model wide → Model wide × Bool}
    {x : Model narrow} (hx : x.toNatBits ∉ throughNonfinite narrow wide f) :
    isFinite (f (cast narrow wide x)).1 = true := by
  unfold throughNonfinite at hx
  simp only [List.mem_filter, List.mem_range, not_and] at hx
  have h := hx (toNatBits_lt_two_pow x)
  rw [ofNatBits_toNatBits] at h
  simpa using h

/-- A word that neither list holds passes the check at one argument. -/
theorem throughChecked_of_not_mem {f : Model wide → Model wide × Bool} {x : Model narrow}
    (hfinite : x.toNatBits ∉ throughNonfinite narrow wide f)
    (hx : x.toNatBits ∉ throughCheckedFailures narrow wide f) :
    throughChecked narrow wide f x = true :=
  throughChecked_of_isFinite_of_not_mem (isFinite_of_not_mem_throughNonfinite hfinite) hx

/-! ## A wide function of two arguments with a certificate -/

/--
The check of a function of two arguments with a certificate at one pair of arguments of
`narrow`: the wide value is certified and finite, and it passes the single-rounding check. It is
`throughChecked` for the function of the first argument at the converted second one.
-/
def throughChecked₂ (narrow wide : FloatFormat)
    (f : Model wide → Model wide → Model wide × Bool) (x y : Model narrow) : Bool :=
  throughChecked narrow wide (fun u => f u (cast narrow wide y)) x

/--
**Two arguments through a wider format, at one checked pair.** For an IEEE format `wide`, a
narrow format whose overflow word is not finite, and a function `f` of two arguments that
returns a value and a certificate under which the value meets the contract of one rounding of
`t` to nearest even: at a pair that passes `throughChecked₂`, the value rounded to the narrow
format meets the contract of one rounding of `t`.
-/
theorem through₂_roundsTo_of_throughChecked₂ (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) {f : Model wide → Model wide → Model wide × Bool}
    {x y : Model narrow} {t : ℝ} {sign : Bool}
    (hf : (f (cast narrow wide x) (cast narrow wide y)).2 = true →
      RoundsTo wide .nearest t sign (f (cast narrow wide x) (cast narrow wide y)).1)
    (hcheck : throughChecked₂ narrow wide f x y = true) :
    RoundsTo narrow .nearest t sign (through₂ narrow wide (fun a b => (f a b).1) x y) :=
  through_roundsTo_of_throughChecked (f := fun u => f u (cast narrow wide y)) hwide hnarrow hf
    hcheck

/--
Whether a function of three arguments with a certificate, computed in `wide`, passes the check
at one triple of `narrow`. It is `throughChecked` for the function of the first argument at the
converted others.
-/
def throughChecked₃ (narrow wide : FloatFormat)
    (f : Model wide → Model wide → Model wide → Model wide × Bool) (x y z : Model narrow) :
    Bool :=
  throughChecked narrow wide (fun u => f u (cast narrow wide y) (cast narrow wide z)) x

/--
**Three arguments through a wider format, at one checked triple.** For an IEEE format `wide`, a
narrow format whose overflow word is not finite, and a function `f` of three arguments that
returns a value and a certificate under which the value meets the contract of one rounding of
`t` to nearest even: at a triple that passes `throughChecked₃`, the value rounded to the narrow
format meets the contract of one rounding of `t`.
-/
theorem through₃_roundsTo_of_throughChecked₃ (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite)
    {f : Model wide → Model wide → Model wide → Model wide × Bool} {x y z : Model narrow}
    {t : ℝ} {sign : Bool}
    (hf : (f (cast narrow wide x) (cast narrow wide y) (cast narrow wide z)).2 = true →
      RoundsTo wide .nearest t sign
        (f (cast narrow wide x) (cast narrow wide y) (cast narrow wide z)).1)
    (hcheck : throughChecked₃ narrow wide f x y z = true) :
    RoundsTo narrow .nearest t sign (through₃ narrow wide (fun a b c => (f a b c).1) x y z) :=
  through_roundsTo_of_throughChecked
    (f := fun u => f u (cast narrow wide y) (cast narrow wide z)) hwide hnarrow hf hcheck

end Model
end FloatLib.Floats.Formats.BinaryInterchange
