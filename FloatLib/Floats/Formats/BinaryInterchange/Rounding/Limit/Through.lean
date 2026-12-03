/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.ThroughFunction
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Limit.Proof
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Recommended.Through

/-!
# A function of `LimitRounding` in a narrow format, through a wider one

A format with few words can take a function of `LimitRounding` from a wider IEEE format:
convert the argument, apply the function there, and round the result back. `Model.through` is
that composition, and `through_unary_roundsTo` says when it is the real result `v` rounded once:
for an IEEE format `wide` that `narrow` extends, a narrow format whose overflow word is not
finite, a rule that denotes `v` at the finite argument, with `v ≠ 0` or a positive zero for an
exact zero, a finite wide result, and a word that `Model.throughCheckedFailures` does not list.
The list holds the words at which the wide result has no certificate, or is finite and fails
the single-rounding check. Lean's kernel evaluates it for an 8-bit format.
`through_unary_roundsTo_of_throughChecked` is the statement at one argument that passes
`Model.throughChecked`, for a check on a part of a format: `throughCheckedWhere` is that check
at every finite word whose value satisfies a decidable condition, and `throughCheckedWithin`
at every finite nonzero word up to a magnitude.

`through_binary_roundsTo_of_throughChecked₂` is the statement for a function of two operands at
one pair that passes `Model.throughChecked₂`, and `throughCheckedWhere₂` is that check at every
pair of finite words whose values satisfy a decidable condition.
`through_ternary_roundsTo_of_throughChecked₃` and `throughCheckedWhere₃` are the same for a
function of three operands, on the triples of words whose values satisfy three conditions.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model.LimitRounding

open ComparisonRounding (Operand)
open Transcendentals.CorrectlyRounded (toRat?_cast_of_extends)

variable {narrow wide : FloatFormat}

/--
**A function of `LimitRounding` through a wider format, at one checked argument.** For an IEEE
format `wide` that extends `narrow`, a narrow format whose overflow word is not finite, and a
finite argument with the exact value `q` whose rule delivers the real `v`, which is not zero or
comes with a positive zero for an exact zero: when the argument passes `throughChecked`, so that
the wide result is certified and finite and passes the single-rounding check, the function of
`wide` at the converted argument, rounded to `narrow`, meets the contract of one rounding of `v`
to nearest even.
-/
theorem through_unary_roundsTo_of_throughChecked (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) (hext : narrow.Extends wide) {rule : Operand → Rule}
    {x : Model narrow} {q : ℚ} (hq : toRat? x = some q) {v : ℝ}
    (hrule : ∀ negative, (rule (.finite negative q)).Denotes v)
    (hv : v ≠ 0 ∨ ∀ negative, (rule (.finite negative q)).zeroSign = false)
    (hcheck : throughChecked narrow wide (fun y => unary rule y) x = true) :
    RoundsTo narrow .nearest v (decide (v < 0))
      (through narrow wide (fun y => (unary rule y).1) x) :=
  through_roundsTo_of_throughChecked (f := fun y => unary rule y) hwide hnarrow
    (fun hcertified =>
      unary_roundsTo hwide (toRat?_cast_of_extends hext hwide hq) (hrule _)
        (hv.imp id fun hzero => hzero _) .nearest hcertified)
    hcheck

/--
**A function of `LimitRounding` through a wider format is rounded once.** The same statement for
an argument whose wide result is finite and whose word is not in `throughCheckedFailures`.
-/
theorem through_unary_roundsTo (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) (hext : narrow.Extends wide) {rule : Operand → Rule}
    {x : Model narrow} {q : ℚ} (hq : toRat? x = some q) {v : ℝ}
    (hrule : ∀ negative, (rule (.finite negative q)).Denotes v)
    (hv : v ≠ 0 ∨ ∀ negative, (rule (.finite negative q)).zeroSign = false)
    (hfinite : isFinite (unary rule (cast narrow wide x)).1 = true)
    (hx : x.toNatBits ∉ throughCheckedFailures narrow wide fun y => unary rule y) :
    RoundsTo narrow .nearest v (decide (v < 0))
      (through narrow wide (fun y => (unary rule y).1) x) :=
  through_unary_roundsTo_of_throughChecked hwide hnarrow hext hq hrule hv
    (throughChecked_of_isFinite_of_not_mem hfinite hx)

/-! ## A check on a part of a format -/

/-- The words of a format, as natural numbers, whose value is finite and satisfies `p`. -/
def wordsWhere (narrow : FloatFormat) (p : ℚ → Bool) : List Nat :=
  (List.range (2 ^ narrow.bitWidth)).filter fun word =>
    match toRat? (ofNatBits word : Model narrow) with
    | some q => p q
    | none => false

/-- Whether a function with a certificate passes `throughChecked` at every word of
`wordsWhere narrow p`. Lean's kernel evaluates it for a format with few words. -/
def throughCheckedWhere (narrow wide : FloatFormat) (f : Model wide → Model wide × Bool)
    (p : ℚ → Bool) : Bool :=
  (wordsWhere narrow p).all fun word => throughChecked narrow wide f (ofNatBits word)

/-- The word of a finite argument whose value satisfies `p` is one of `wordsWhere narrow p`. -/
theorem mem_wordsWhere {p : ℚ → Bool} {x : Model narrow} {q : ℚ} (hq : toRat? x = some q)
    (hp : p q = true) : x.toNatBits ∈ wordsWhere narrow p := by
  unfold wordsWhere
  rw [List.mem_filter, List.mem_range, ofNatBits_toNatBits, hq]
  exact ⟨toNatBits_lt_two_pow x, hp⟩

/-- A function that passes `throughCheckedWhere` passes `throughChecked` at every finite
argument whose value satisfies `p`. -/
theorem throughChecked_of_throughCheckedWhere {f : Model wide → Model wide × Bool}
    {p : ℚ → Bool} (h : throughCheckedWhere narrow wide f p = true) {x : Model narrow} {q : ℚ}
    (hq : toRat? x = some q) (hp : p q = true) : throughChecked narrow wide f x = true := by
  have hword := List.all_eq_true.mp h _ (mem_wordsWhere hq hp)
  rwa [ofNatBits_toNatBits] at hword

/-- Whether a function with a certificate passes `throughChecked` at every word whose value is
finite, not zero and at most `bound` in magnitude. Lean's kernel evaluates it for a format with
few words. -/
def throughCheckedWithin (narrow wide : FloatFormat) (f : Model wide → Model wide × Bool)
    (bound : ℚ) : Bool :=
  throughCheckedWhere narrow wide f fun q => decide (q ≠ 0 ∧ |q| ≤ bound)

/-- A function that passes `throughCheckedWithin` passes `throughChecked` at every finite
nonzero argument of magnitude at most the bound. -/
theorem throughChecked_of_throughCheckedWithin {f : Model wide → Model wide × Bool} {bound : ℚ}
    (h : throughCheckedWithin narrow wide f bound = true) {x : Model narrow} {q : ℚ}
    (hq : toRat? x = some q) (hne : q ≠ 0) (hbound : |q| ≤ bound) :
    throughChecked narrow wide f x = true :=
  throughChecked_of_throughCheckedWhere h hq (decide_eq_true ⟨hne, hbound⟩)

/-! ## A function of two operands -/

/--
**A function of two operands through a wider format, at one checked pair.** For an IEEE format
`wide` that extends `narrow`, a narrow format whose overflow word is not finite, and finite
arguments with the exact values `p` and `q` whose rule delivers the real `v`, which is not zero
or comes with a positive zero for an exact zero: when the pair passes `throughChecked₂`, the
function of `wide` at the converted arguments, rounded to `narrow`, meets the contract of one
rounding of `v` to nearest even.
-/
theorem through_binary_roundsTo_of_throughChecked₂ (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) (hext : narrow.Extends wide)
    {rule : Operand → Operand → Rule} {x y : Model narrow} {p q : ℚ} (hp : toRat? x = some p)
    (hq : toRat? y = some q) {v : ℝ}
    (hrule : ∀ sx sy, (rule (.finite sx p) (.finite sy q)).Denotes v)
    (hv : v ≠ 0 ∨ ∀ sx sy, (rule (.finite sx p) (.finite sy q)).zeroSign = false)
    (hcheck : throughChecked₂ narrow wide (fun a b => binary rule a b) x y = true) :
    RoundsTo narrow .nearest v (decide (v < 0))
      (through₂ narrow wide (fun a b => (binary rule a b).1) x y) :=
  through₂_roundsTo_of_throughChecked₂ (f := fun a b => binary rule a b) hwide hnarrow
    (fun hcertified =>
      binary_roundsTo hwide (toRat?_cast_of_extends hext hwide hp)
        (toRat?_cast_of_extends hext hwide hq) (hrule _ _) (hv.imp id fun hzero => hzero _ _)
        .nearest hcertified)
    hcheck

/-- Whether a function of two arguments with a certificate passes `throughChecked₂` at every
pair of finite words whose values satisfy `p`. Lean's kernel evaluates it for a format with few
words and a condition that few pairs satisfy. -/
def throughCheckedWhere₂ (narrow wide : FloatFormat)
    (f : Model wide → Model wide → Model wide × Bool) (p : ℚ → ℚ → Bool) : Bool :=
  (List.range (2 ^ narrow.bitWidth)).all fun first =>
    (List.range (2 ^ narrow.bitWidth)).all fun second =>
      match toRat? (ofNatBits first : Model narrow), toRat? (ofNatBits second : Model narrow) with
      | some u, some v =>
          !p u v || throughChecked₂ narrow wide f (ofNatBits first) (ofNatBits second)
      | _, _ => true

/-- A function that passes `throughCheckedWhere₂` passes `throughChecked₂` at every pair of
finite arguments whose values satisfy `p`. -/
theorem throughChecked₂_of_throughCheckedWhere₂
    {f : Model wide → Model wide → Model wide × Bool} {p : ℚ → ℚ → Bool}
    (h : throughCheckedWhere₂ narrow wide f p = true) {x y : Model narrow} {u v : ℚ}
    (hx : toRat? x = some u) (hy : toRat? y = some v) (hp : p u v = true) :
    throughChecked₂ narrow wide f x y = true := by
  have hfirst := List.all_eq_true.mp h x.toNatBits
    (List.mem_range.mpr (toNatBits_lt_two_pow x))
  have hsecond := List.all_eq_true.mp hfirst y.toNatBits
    (List.mem_range.mpr (toNatBits_lt_two_pow y))
  rw [ofNatBits_toNatBits, ofNatBits_toNatBits, hx, hy] at hsecond
  simpa [hp] using hsecond

/-! ## A function of three operands -/

/--
**A function of three operands through a wider format, at one checked triple.** For an IEEE
format `wide` that extends `narrow`, a narrow format whose overflow word is not finite, and
finite arguments with the exact values `p`, `q` and `r` whose rule delivers the real `v`, which
is not zero or comes with a positive zero for an exact zero: when the triple passes
`throughChecked₃`, the function of `wide` at the converted arguments, rounded to `narrow`, meets
the contract of one rounding of `v` to nearest even.
-/
theorem through_ternary_roundsTo_of_throughChecked₃ (hwide : wide.isIEEE = true)
    (hnarrow : narrow.encoding ≠ .finite) (hext : narrow.Extends wide)
    {rule : Operand → Operand → Operand → Rule} {x y z : Model narrow} {p q r : ℚ}
    (hp : toRat? x = some p) (hq : toRat? y = some q) (hr : toRat? z = some r) {v : ℝ}
    (hrule : ∀ sx sy sz, (rule (.finite sx p) (.finite sy q) (.finite sz r)).Denotes v)
    (hv : v ≠ 0 ∨
      ∀ sx sy sz, (rule (.finite sx p) (.finite sy q) (.finite sz r)).zeroSign = false)
    (hcheck : throughChecked₃ narrow wide (fun a b c => ternary rule a b c) x y z = true) :
    RoundsTo narrow .nearest v (decide (v < 0))
      (through₃ narrow wide (fun a b c => (ternary rule a b c).1) x y z) :=
  through₃_roundsTo_of_throughChecked₃ (f := fun a b c => ternary rule a b c) hwide hnarrow
    (fun hcertified =>
      ternary_roundsTo hwide (toRat?_cast_of_extends hext hwide hp)
        (toRat?_cast_of_extends hext hwide hq) (toRat?_cast_of_extends hext hwide hr)
        (hrule _ _ _) (hv.imp id fun hzero => hzero _ _ _) .nearest hcertified)
    hcheck

/-- Whether a function of three arguments with a certificate passes `throughChecked₃` at every
triple of finite words whose values satisfy `p`, `q` and `r` in turn. Lean's kernel evaluates it
for a format with few words and conditions that few words satisfy. -/
def throughCheckedWhere₃ (narrow wide : FloatFormat)
    (f : Model wide → Model wide → Model wide → Model wide × Bool) (p q r : ℚ → Bool) : Bool :=
  (wordsWhere narrow p).all fun first =>
    (wordsWhere narrow q).all fun second =>
      (wordsWhere narrow r).all fun third =>
        throughChecked₃ narrow wide f (ofNatBits first) (ofNatBits second) (ofNatBits third)

/-- A function that passes `throughCheckedWhere₃` passes `throughChecked₃` at every triple of
finite arguments whose values satisfy `p`, `q` and `r` in turn. -/
theorem throughChecked₃_of_throughCheckedWhere₃
    {f : Model wide → Model wide → Model wide → Model wide × Bool} {p q r : ℚ → Bool}
    (h : throughCheckedWhere₃ narrow wide f p q r = true) {x y z : Model narrow} {u v w : ℚ}
    (hx : toRat? x = some u) (hy : toRat? y = some v) (hz : toRat? z = some w)
    (hp : p u = true) (hq : q v = true) (hr : r w = true) :
    throughChecked₃ narrow wide f x y z = true := by
  have hfirst := List.all_eq_true.mp h _ (mem_wordsWhere hx hp)
  have hsecond := List.all_eq_true.mp hfirst _ (mem_wordsWhere hy hq)
  have hthird := List.all_eq_true.mp hsecond _ (mem_wordsWhere hz hr)
  rwa [ofNatBits_toNatBits, ofNatBits_toNatBits, ofNatBits_toNatBits] at hthird

end FloatLib.Floats.Formats.BinaryInterchange.Model.LimitRounding
