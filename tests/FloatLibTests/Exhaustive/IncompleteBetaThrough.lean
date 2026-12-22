/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.IncompleteBetaThrough

/-!
# The incomplete beta function of the 8-bit formats, on blocks of triples

In E4M3 and E5M2, `betainc` computed in binary32 and rounded back is `I_x (a, b)` rounded once
on a block of triples: the parameters `a` and `b` that are multiples of a quarter and not
integers, in `[1 / 2, 2]` for E4M3 and in `[1 / 2, 4]` for E5M2, and every `x` in
`[1 / 8, 7 / 8]`. That is 575 triples of E4M3 and 588 of E5M2. Lean's kernel evaluates
`LimitRounding.throughCheckedWhere₃` on the block, in one statement for each value of `a`: one
statement for a whole block is more than the kernel's budget for one declaration.

An 8-bit format has `2 ^ 24` triples, too many for the kernel. Integer parameters are left out
of the block: there the function is algebraic in `x`, and its value can be exactly halfway
between two words of the narrow format, where the check does not hold although the result is
right. At whole-number parameters with `x ^ (a + b - 1)` of at most `betaincExactBits` bits, as
at every whole-number triple of E4M3, `betainc` of the narrow format rounds the exact value
itself (`betaincChecked_natCast`). The statement at one triple, `through_betainc_roundsTo`, holds
at every triple that passes the check.

This module is in the exhaustive tier of the tests (`FloatLibTests.Exhaustive`), outside the
default target. The default suite checks twelve triples of E4M3 in
`Conformance.BinaryInterchange.IncompleteBeta`.
-/

@[expose] public section

namespace FloatLibTests.Exhaustive.IncompleteBetaThrough

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open Model

/-- The one value `a`. -/
def isValue (a q : ℚ) : Bool :=
  decide (q = a)

/-- The parameters of a block: the multiples of a quarter between `lower` and `upper` that are
not integers. -/
def isParameter (lower upper q : ℚ) : Bool :=
  decide ((4 * q).den = 1 ∧ q.den ≠ 1 ∧ lower ≤ q ∧ q ≤ upper)

/-- The arguments of a block: from `1 / 8` to `7 / 8`. -/
def isArgument (q : ℚ) : Bool :=
  decide (1 / 8 ≤ q ∧ q ≤ 7 / 8)

/-- The values of `a` in the block of E4M3. -/
def valuesE4M3 : List ℚ := [1 / 2, 3 / 4, 5 / 4, 3 / 2, 7 / 4]

/-- The values of `a` in the block of E5M2. -/
def valuesE5M2 : List ℚ := [1 / 2, 3 / 4, 5 / 4, 3 / 2, 7 / 4, 5 / 2, 7 / 2]

/-! ## The check at every triple of the block of E4M3 -/

/-- `betainc` through binary32 at every triple of the block of E4M3 with `a = 1 / 2`. -/
theorem betainc_checked_e4m3_half :
    LimitRounding.throughCheckedWhere₃ FloatFormat.e4m3 FloatFormat.binary32
      (fun u v w => betaincChecked u v w) (isValue (1 / 2)) (isParameter (1 / 2) 2)
      isArgument = true := by
  decide +kernel

/-- `betainc` through binary32 at every triple of the block of E4M3 with `a = 3 / 4`. -/
theorem betainc_checked_e4m3_threeQuarters :
    LimitRounding.throughCheckedWhere₃ FloatFormat.e4m3 FloatFormat.binary32
      (fun u v w => betaincChecked u v w) (isValue (3 / 4)) (isParameter (1 / 2) 2)
      isArgument = true := by
  decide +kernel

/-- `betainc` through binary32 at every triple of the block of E4M3 with `a = 5 / 4`. -/
theorem betainc_checked_e4m3_fiveQuarters :
    LimitRounding.throughCheckedWhere₃ FloatFormat.e4m3 FloatFormat.binary32
      (fun u v w => betaincChecked u v w) (isValue (5 / 4)) (isParameter (1 / 2) 2)
      isArgument = true := by
  decide +kernel

/-- `betainc` through binary32 at every triple of the block of E4M3 with `a = 3 / 2`. -/
theorem betainc_checked_e4m3_threeHalves :
    LimitRounding.throughCheckedWhere₃ FloatFormat.e4m3 FloatFormat.binary32
      (fun u v w => betaincChecked u v w) (isValue (3 / 2)) (isParameter (1 / 2) 2)
      isArgument = true := by
  decide +kernel

/-- `betainc` through binary32 at every triple of the block of E4M3 with `a = 7 / 4`. -/
theorem betainc_checked_e4m3_sevenQuarters :
    LimitRounding.throughCheckedWhere₃ FloatFormat.e4m3 FloatFormat.binary32
      (fun u v w => betaincChecked u v w) (isValue (7 / 4)) (isParameter (1 / 2) 2)
      isArgument = true := by
  decide +kernel

/-! ## The check at every triple of the block of E5M2 -/

/-- `betainc` through binary32 at every triple of the block of E5M2 with `a = 1 / 2`. -/
theorem betainc_checked_e5m2_half :
    LimitRounding.throughCheckedWhere₃ FloatFormat.e5m2 FloatFormat.binary32
      (fun u v w => betaincChecked u v w) (isValue (1 / 2)) (isParameter (1 / 2) 4)
      isArgument = true := by
  decide +kernel

/-- `betainc` through binary32 at every triple of the block of E5M2 with `a = 3 / 4`. -/
theorem betainc_checked_e5m2_threeQuarters :
    LimitRounding.throughCheckedWhere₃ FloatFormat.e5m2 FloatFormat.binary32
      (fun u v w => betaincChecked u v w) (isValue (3 / 4)) (isParameter (1 / 2) 4)
      isArgument = true := by
  decide +kernel

/-- `betainc` through binary32 at every triple of the block of E5M2 with `a = 5 / 4`. -/
theorem betainc_checked_e5m2_fiveQuarters :
    LimitRounding.throughCheckedWhere₃ FloatFormat.e5m2 FloatFormat.binary32
      (fun u v w => betaincChecked u v w) (isValue (5 / 4)) (isParameter (1 / 2) 4)
      isArgument = true := by
  decide +kernel

/-- `betainc` through binary32 at every triple of the block of E5M2 with `a = 3 / 2`. -/
theorem betainc_checked_e5m2_threeHalves :
    LimitRounding.throughCheckedWhere₃ FloatFormat.e5m2 FloatFormat.binary32
      (fun u v w => betaincChecked u v w) (isValue (3 / 2)) (isParameter (1 / 2) 4)
      isArgument = true := by
  decide +kernel

/-- `betainc` through binary32 at every triple of the block of E5M2 with `a = 7 / 4`. -/
theorem betainc_checked_e5m2_sevenQuarters :
    LimitRounding.throughCheckedWhere₃ FloatFormat.e5m2 FloatFormat.binary32
      (fun u v w => betaincChecked u v w) (isValue (7 / 4)) (isParameter (1 / 2) 4)
      isArgument = true := by
  decide +kernel

/-- `betainc` through binary32 at every triple of the block of E5M2 with `a = 5 / 2`. -/
theorem betainc_checked_e5m2_fiveHalves :
    LimitRounding.throughCheckedWhere₃ FloatFormat.e5m2 FloatFormat.binary32
      (fun u v w => betaincChecked u v w) (isValue (5 / 2)) (isParameter (1 / 2) 4)
      isArgument = true := by
  decide +kernel

/-- `betainc` through binary32 at every triple of the block of E5M2 with `a = 7 / 2`. -/
theorem betainc_checked_e5m2_sevenHalves :
    LimitRounding.throughCheckedWhere₃ FloatFormat.e5m2 FloatFormat.binary32
      (fun u v w => betaincChecked u v w) (isValue (7 / 2)) (isParameter (1 / 2) 4)
      isArgument = true := by
  decide +kernel

/-! ## The statements -/

/-- A parameter of a block is positive. -/
theorem pos_of_isParameter {lower upper q : ℚ} (hlower : 0 < lower)
    (h : isParameter lower upper q = true) : 0 < q :=
  hlower.trans_le (of_decide_eq_true h).2.2.1

/-- An argument of a block is in `[0, 1]`. -/
theorem mem_of_isArgument {q : ℚ} (h : isArgument q = true) : 0 ≤ q ∧ q ≤ 1 :=
  ⟨by linarith [(of_decide_eq_true h).1], by linarith [(of_decide_eq_true h).2]⟩

/-- The check at every triple of the block of E4M3. -/
theorem betainc_checked_e4m3 {p : ℚ} (hp : p ∈ valuesE4M3) :
    LimitRounding.throughCheckedWhere₃ FloatFormat.e4m3 FloatFormat.binary32
      (fun u v w => betaincChecked u v w) (isValue p) (isParameter (1 / 2) 2) isArgument =
        true := by
  simp only [valuesE4M3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact betainc_checked_e4m3_half
  · exact betainc_checked_e4m3_threeQuarters
  · exact betainc_checked_e4m3_fiveQuarters
  · exact betainc_checked_e4m3_threeHalves
  · exact betainc_checked_e4m3_sevenQuarters

/-- The check at every triple of the block of E5M2. -/
theorem betainc_checked_e5m2 {p : ℚ} (hp : p ∈ valuesE5M2) :
    LimitRounding.throughCheckedWhere₃ FloatFormat.e5m2 FloatFormat.binary32
      (fun u v w => betaincChecked u v w) (isValue p) (isParameter (1 / 2) 4) isArgument =
        true := by
  simp only [valuesE5M2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact betainc_checked_e5m2_half
  · exact betainc_checked_e5m2_threeQuarters
  · exact betainc_checked_e5m2_fiveQuarters
  · exact betainc_checked_e5m2_threeHalves
  · exact betainc_checked_e5m2_sevenQuarters
  · exact betainc_checked_e5m2_fiveHalves
  · exact betainc_checked_e5m2_sevenHalves

/-- The values of `a` of a block are positive. -/
theorem pos_of_mem_values {p : ℚ} (hp : p ∈ valuesE5M2) : 0 < p := by
  simp only [valuesE5M2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The values of `a` in the block of E4M3 are among those of E5M2. -/
theorem mem_valuesE5M2_of_mem {p : ℚ} (hp : p ∈ valuesE4M3) : p ∈ valuesE5M2 := by
  simp only [valuesE4M3, List.mem_cons, List.not_mem_nil, or_false] at hp
  simp only [valuesE5M2, List.mem_cons, List.not_mem_nil, or_false]
  tauto

/-- In E4M3, `betainc` computed in binary32 and rounded back is `I_r (p, q)` rounded once, at
every triple of the block. -/
theorem betainc_e4m3 {a b x : Model FloatFormat.e4m3} {p q r : ℚ} (ha : toRat? a = some p)
    (hb : toRat? b = some q) (hx : toRat? x = some r) (hp : p ∈ valuesE4M3)
    (hq : isParameter (1 / 2) 2 q = true) (hr : isArgument r = true) :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.betainc p q r) false
      (through₃ FloatFormat.e4m3 FloatFormat.binary32 (fun u v w => betainc u v w) a b x) :=
  through_betainc_roundsTo (by decide) (by decide) (by decide) ha hb hx
    (pos_of_mem_values (mem_valuesE5M2_of_mem hp)) (pos_of_isParameter (by norm_num) hq)
    (mem_of_isArgument hr).1 (mem_of_isArgument hr).2
    (LimitRounding.throughChecked₃_of_throughCheckedWhere₃ (betainc_checked_e4m3 hp) ha hb hx
      (decide_eq_true rfl) hq hr)

/-- In E5M2, `betainc` computed in binary32 and rounded back is `I_r (p, q)` rounded once, at
every triple of the block. -/
theorem betainc_e5m2 {a b x : Model FloatFormat.e5m2} {p q r : ℚ} (ha : toRat? a = some p)
    (hb : toRat? b = some q) (hx : toRat? x = some r) (hp : p ∈ valuesE5M2)
    (hq : isParameter (1 / 2) 4 q = true) (hr : isArgument r = true) :
    RoundsTo FloatFormat.e5m2 .nearest (FloatLib.Numerics.betainc p q r) false
      (through₃ FloatFormat.e5m2 FloatFormat.binary32 (fun u v w => betainc u v w) a b x) :=
  through_betainc_roundsTo (by decide) (by decide) (by decide) ha hb hx
    (pos_of_mem_values hp) (pos_of_isParameter (by norm_num) hq)
    (mem_of_isArgument hr).1 (mem_of_isArgument hr).2
    (LimitRounding.throughChecked₃_of_throughCheckedWhere₃ (betainc_checked_e5m2 hp) ha hb hx
      (decide_eq_true rfl) hq hr)

-- The theorems rest on the three standard axioms only.
run_cmd do
  for name in [``through_betainc_roundsTo, ``betainc_checked_e4m3, ``betainc_checked_e5m2,
      ``betainc_e4m3, ``betainc_e5m2] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Exhaustive.IncompleteBetaThrough
