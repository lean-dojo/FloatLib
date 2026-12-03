/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Recommended.Through

/-!
# Functions of the 8-bit formats computed through binary32 and binary64

The construction of `Conversion.Cast.ThroughFunction` on the 8-bit formats E4M3, E4M3FNUZ, E5M2
and E5M2FNUZ: a function computed in a wider format and rounded back is the exact value rounded
once at every word that passes the single-rounding check, and Lean's kernel evaluates the check
at all 256 words.

* The words that fail the check, by evaluation in the kernel. There is none for `tanh` in E4M3,
  `atan` in E4M3FNUZ and `sin` in E5M2FNUZ. For `exp2` in E4M3 it is `-10`, and for `log2` in
  E5M2 eight powers of two. Each of these exact results is a midpoint of the narrow format that
  binary32 holds.
* So `tanh` computed through binary32 is the correctly rounded `tanh` of E4M3 at every finite
  argument with a nonzero result (`tanh_e4m3`), and `exp2` at every word but `-10`, where the
  two words are equal by evaluation.
* A function with no implementation in the narrow format: for any function of binary32 that
  meets the contract of one rounding of a real function `F`, an empty list of failures gives the
  contract in E5M2 at every finite argument. A special function with a correctly rounded
  binary32 implementation is an instance.
* A function with an error bound in the wide format: two words that enclose the exact value and
  round alike.
* A power through binary64 at one pair of E4M3 words.

The lists are kernel evaluations at the named function and format. The other functions and
formats have the theorem `Function.through_apply` and no evaluated list here.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.ThroughFunction

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open Model Model.Transcendentals.CorrectlyRounded

/-! ## The check at every word -/

/-- `tanh` in E4M3 through binary32: the check passes at every word with a finite result. -/
theorem tanh_failures : throughFailures FloatFormat.e4m3 FloatFormat.binary32
    (fun y => (Function.tanh.apply y).value) = [] := by
  decide +kernel

/-- `exp2` in E4M3 through binary32: the check fails at the word `0xD2`, which is `-10`. There
`2 ^ -10` is the midpoint of the least positive number `2 ^ -9` and zero. -/
theorem exp2_failures : throughFailures FloatFormat.e4m3 FloatFormat.binary32
    (fun y => (Function.exp2.apply y).value) = [210] := by
  decide +kernel

/-- `log2` in E5M2 through binary32: the check fails at eight powers of two whose logarithms,
the integers `±9`, `±11`, `±13` and `±15`, are midpoints of two numbers of three bits. -/
theorem log2_failures : throughFailures FloatFormat.e5m2 FloatFormat.binary32
    (fun y => (Function.log2.apply y).value) = [2, 8, 16, 24, 96, 104, 112, 120] := by
  decide +kernel

/-- `atan` in E4M3FNUZ and `sin` in E5M2FNUZ, formats with one zero and no infinity: the check
passes at every word. -/
theorem atan_sin_failures :
    throughFailures FloatFormat.e4m3fnuz FloatFormat.binary32
        (fun y => (Function.atan.apply y).value) = [] ∧
      throughFailures FloatFormat.e5m2fnuz FloatFormat.binary32
        (fun y => (Function.sin.apply y).value) = [] := by
  decide +kernel

/-! ## The function of the narrow format -/

/-- `tanh` computed in binary32 and rounded to E4M3 is the correctly rounded `tanh` of E4M3, at
every finite argument with a nonzero result. -/
theorem tanh_e4m3 {x : Model FloatFormat.e4m3} {q : ℚ} (hq : toRat? x = some q)
    (hne : Function.tanh.real q ≠ 0)
    (hfinite : isFinite (Function.tanh.apply
      (cast FloatFormat.e4m3 FloatFormat.binary32 x)).value = true) :
    through FloatFormat.e4m3 FloatFormat.binary32 (fun y => (Function.tanh.apply y).value) x =
      (Function.tanh.apply x).value :=
  Function.tanh.through_apply (by decide) (by decide) (by decide) hq trivial hne hfinite
    (by rw [tanh_failures]; exact List.not_mem_nil)

/-- `exp2` computed in binary32 and rounded to E4M3 is the correctly rounded `exp2` of E4M3 at
every finite argument but `-10`, by the check, and at `-10` by evaluation: the wide result is
exact there. -/
theorem exp2_e4m3 {x : Model FloatFormat.e4m3} {q : ℚ} (hq : toRat? x = some q)
    (hfinite : isFinite (Function.exp2.apply
      (cast FloatFormat.e4m3 FloatFormat.binary32 x)).value = true) :
    through FloatFormat.e4m3 FloatFormat.binary32 (fun y => (Function.exp2.apply y).value) x =
      (Function.exp2.apply x).value := by
  by_cases hword : x.toNatBits = 210
  · have hx : x = Model.ofNatBits 210 := by rw [← hword, Model.ofNatBits_toNatBits]
    rw [hx]
    decide +kernel
  · exact Function.exp2.through_apply (by decide) (by decide) (by decide) hq trivial
      (Real.rpow_pos_of_pos two_pos _).ne' hfinite (by rw [exp2_failures]; simpa using hword)

/-- At `-10` the wide result is the exact value `2 ^ -10`, so it needs no check: rounded to
E4M3 it meets the contract of one rounding of that value. -/
example :
    RoundsTo FloatFormat.e4m3 .nearest (((1 / 1024 : ℚ) : ℝ)) false
      (through FloatFormat.e4m3 FloatFormat.binary32 (fun y => (Function.exp2.apply y).value)
        (Model.ofNatBits 210)) := by
  have hexact : toRat? (Function.exp2.apply (cast FloatFormat.e4m3 FloatFormat.binary32
      (Model.ofNatBits 210))).value = some (1 / 1024) := by
    decide +kernel
  have hfinite : isFinite (Function.exp2.apply (cast FloatFormat.e4m3 FloatFormat.binary32
      (Model.ofNatBits 210))).value = true := by
    decide +kernel
  have hsign : signBit (Function.exp2.apply (cast FloatFormat.e4m3 FloatFormat.binary32
      (Model.ofNatBits 210))).value = false := by
    decide +kernel
  have h := cast_roundsTo_of_toReal_eq (narrow := FloatFormat.e4m3) hfinite
    (Algebraic.toReal_of_toRat?_eq_some hexact)
  rwa [hsign] at h

/-! ## A function with no implementation in the narrow format -/

/-- For any function of binary32 that rounds a real function `F` once at every finite argument,
an empty list of failures gives the contract of one rounding in E5M2 at every finite argument
with a finite wide result. The list is decided by evaluation for a given function. -/
example (f : Model FloatFormat.binary32 → Model FloatFormat.binary32) (F : ℝ → ℝ)
    (hf : ∀ y : Model FloatFormat.binary32, isFinite y = true →
      RoundsTo FloatFormat.binary32 .nearest (F (toReal y)) (decide (F (toReal y) < 0)) (f y))
    (hfailures : throughFailures FloatFormat.e5m2 FloatFormat.binary32 f = [])
    (x : Model FloatFormat.e5m2) (hx : isFinite x = true)
    (hfinite : isFinite (f (cast FloatFormat.e5m2 FloatFormat.binary32 x)) = true) :
    RoundsTo FloatFormat.e5m2 .nearest (F (toReal x)) (decide (F (toReal x) < 0))
      (through FloatFormat.e5m2 FloatFormat.binary32 f x) := by
  have h := hf _ (isFinite_cast_of_extends (by decide) (by decide) .nearest hx)
  rw [cast_exact_of_extends (by decide) (by decide) .nearest hx] at h
  exact through_roundsTo (by decide) (by decide) h hfinite
    (by rw [hfailures]; exact List.not_mem_nil)

/-- A wide function with an error bound instead of a rounding contract: two finite words that
enclose its result and the exact value, and that round alike in E4M3, give the contract of one
rounding. -/
example (lo y hi : Model FloatFormat.binary64) (t : ℝ) (hlo : isFinite lo = true)
    (hy : isFinite y = true) (hhi : isFinite hi = true) (hloy : toReal lo ≤ toReal y)
    (hyhi : toReal y ≤ toReal hi) (hlot : toReal lo ≤ t) (hthi : t ≤ toReal hi)
    (hcheck : roundsAlike FloatFormat.binary64 FloatFormat.e4m3 lo hi = true) :
    RoundsTo FloatFormat.e4m3 .nearest t (signBit y)
      (cast FloatFormat.binary64 FloatFormat.e4m3 y) :=
  cast_roundsTo_of_roundsAlike (by decide) hlo hy hhi hloy hyhi hlot hthi hcheck

/-! ## Two arguments -/

/-- `1.5 ^ 2.5` in E4M3 through binary64: the wide power passes the check, and the word is the
power of E4M3. -/
example :
    roundsOnce FloatFormat.binary64 FloatFormat.e4m3
        (pow (cast FloatFormat.e4m3 FloatFormat.binary64 (Model.ofNatBits 0x3C))
          (cast FloatFormat.e4m3 FloatFormat.binary64 (Model.ofNatBits 0x42))).value = true ∧
      through₂ FloatFormat.e4m3 FloatFormat.binary64 (fun a b => (pow a b).value)
          (Model.ofNatBits 0x3C) (Model.ofNatBits 0x42) =
        (pow (Model.ofNatBits 0x3C : Model FloatFormat.e4m3) (Model.ofNatBits 0x42)).value := by
  decide +kernel

-- The theorems and the instances rest on the three standard axioms only.
run_cmd do
  for name in [``cast_roundsTo_of_roundsAlike, ``cast_roundsTo_of_roundsOnce,
      ``cast_roundsTo_of_toReal_eq, ``through_roundsTo, ``roundsOnce_of_not_mem_throughFailures,
      ``toReal_nextDown_le_and_le_toReal_nextUp, ``RoundsTo.toReal_of_isFinite,
      ``Function.through_apply, ``toRat?_cast_of_extends, ``tanh_failures, ``exp2_failures,
      ``log2_failures, ``atan_sin_failures, ``tanh_e4m3, ``exp2_e4m3] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Conformance.BinaryInterchange.ThroughFunction
