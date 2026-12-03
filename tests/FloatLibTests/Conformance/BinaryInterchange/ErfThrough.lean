/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.ErfThrough

/-!
# The error function of E4M3, through binary32

An 8-bit format takes `erf` and `erfc` from binary32: convert the argument, apply the function
there, round the result back. This module checks sixteen words of E4M3 in Lean's kernel, the
arguments from `1` to `1.875`, and states what the check gives at one of them. The check at all
256 words of E4M3, E5M2, E4M3FNUZ and E5M2FNUZ is `FloatLibTests.Exhaustive.ErfThrough` in the
exhaustive tier, with the statements for the finite arguments, those of `erf` without zero.

* At the sixteen words the binary32 results of `erf` and `erfc` are certified and pass the
  single-rounding check.
* So `erf 1` in E4M3 through binary32 is `erf 1` rounded once.
* Values in E4M3: `erf 1 = 0.8125`, the nearest of its 256 words to `0.8427`.
* The same for `erfInv` at the sixteen words from `1 / 4` to `0.9375`, and at `1 / 2`.
* The same for `ndtr` at the sixteen words from `1` to `1.875`, and at `1`, and the check at
  the largest words of E5M2.
* The same for `ndtri` at the sixteen words from `1 / 4` to `0.9375`, and at `1 / 4`.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.ErfThrough

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open Model

/-- At the words `0x38` to `0x47` of E4M3, the arguments from `1` to `1.875`, the binary32
results of `erf` and of `erfc` are certified and pass the single-rounding check. -/
theorem erf_sixteen_words :
    (List.range' 0x38 16).all (fun word =>
      (erfChecked (cast FloatFormat.e4m3 FloatFormat.binary32 (Model.ofNatBits word))).2 &&
        roundsOnce FloatFormat.binary32 FloatFormat.e4m3
          (erf (cast FloatFormat.e4m3 FloatFormat.binary32 (Model.ofNatBits word))) &&
        (erfcChecked (cast FloatFormat.e4m3 FloatFormat.binary32 (Model.ofNatBits word))).2 &&
        roundsOnce FloatFormat.binary32 FloatFormat.e4m3
          (erfc (cast FloatFormat.e4m3 FloatFormat.binary32 (Model.ofNatBits word)))) = true := by
  decide +kernel

/-- In E4M3, `erf 1` computed in binary32 and rounded back is `erf 1` rounded once: the binary32
result is certified, and its two neighbours round alike in E4M3. -/
theorem erf_one_e4m3 :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.erf ((1 : ℚ) : ℝ)) false
      (through FloatFormat.e4m3 FloatFormat.binary32 (fun y => erf y) (Model.ofNatBits 0x38)) := by
  have hq : toRat? (cast FloatFormat.e4m3 FloatFormat.binary32 (Model.ofNatBits 0x38)) =
      some 1 := by decide +kernel
  have hchecked : erfChecked (cast FloatFormat.e4m3 FloatFormat.binary32 (Model.ofNatBits 0x38)) =
      (Model.ofNatBits 0x3F57BB3D, true) := by decide +kernel
  have honce : roundsOnce FloatFormat.binary32 FloatFormat.e4m3
      (Model.ofNatBits 0x3F57BB3D : Model FloatFormat.binary32) = true := by decide +kernel
  have hwide := erf_roundsTo (fmt := FloatFormat.binary32) (by decide) hq one_ne_zero .nearest
    (by rw [erfCertified, hchecked])
  rw [erf, hchecked, decide_eq_false (by norm_num)] at hwide
  have hresult : through FloatFormat.e4m3 FloatFormat.binary32 (fun y => erf y)
      (Model.ofNatBits 0x38) = cast FloatFormat.binary32 FloatFormat.e4m3
        (Model.ofNatBits 0x3F57BB3D) := by
    rw [through, erf, hchecked]
  rw [hresult]
  exact cast_roundsTo_of_roundsOnce (by decide) (by decide) hwide (by decide +kernel) honce

/-- At the words `0x28` to `0x37` of E4M3, the arguments from `1 / 4` to `0.9375`, the binary32
result of `erfInv` passes `throughChecked`: it is certified and finite, and its two neighbours
round alike in E4M3. -/
theorem erfInv_sixteen_words :
    (List.range' 0x28 16).all (fun word =>
      throughChecked FloatFormat.e4m3 FloatFormat.binary32 (fun y => erfInvChecked y)
        (Model.ofNatBits word)) = true := by
  decide +kernel

/-- In E4M3, `erfInv (1 / 2)` computed in binary32 and rounded back is `erfInv (1 / 2)` rounded
once. -/
theorem erfInv_half_e4m3 :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.erfInv ((1 / 2 : ℚ) : ℝ)) false
      (through FloatFormat.e4m3 FloatFormat.binary32 (fun y => erfInv y)
        (Model.ofNatBits 0x30)) := by
  have hq : toRat? (Model.ofNatBits 0x30 : Model FloatFormat.e4m3) = some (1 / 2) := by
    decide +kernel
  have h := through_erfInv_roundsTo (wide := FloatFormat.binary32) (by decide) (by decide)
    (by decide) hq (by norm_num) (by rw [abs_of_pos] <;> norm_num) (by decide +kernel)
  rwa [decide_eq_false (by norm_num)] at h

/-- At the words `0x38` to `0x47` of E4M3, the arguments from `1` to `1.875`, the binary32
result of `ndtr` passes `throughChecked`, and in E4M3 `ndtr 1 = 0.8125`, the word nearest to
`0.8413`. -/
theorem ndtr_sixteen_words :
    (List.range' 0x38 16).all (fun word =>
      throughChecked FloatFormat.e4m3 FloatFormat.binary32 (fun y => ndtrChecked y)
        (Model.ofNatBits word)) = true ∧
      through FloatFormat.e4m3 FloatFormat.binary32 (fun y => ndtr y) (Model.ofNatBits 0x38) =
        Model.ofNatBits 0x35 := by
  decide +kernel

/-- At the four largest finite words of E5M2 of each sign, the arguments of magnitude `32768` to
`57344`, the binary32 result of `ndtr` passes `throughChecked`: the bound of the tail decides
it, and no exponential is evaluated. -/
theorem ndtr_largest_words :
    ([0x78, 0x79, 0x7A, 0x7B, 0xF8, 0xF9, 0xFA, 0xFB].all fun word =>
      throughChecked FloatFormat.e5m2 FloatFormat.binary32 (fun y => ndtrChecked y)
        (Model.ofNatBits word)) = true := by
  decide +kernel

/-- At the words `0x28` to `0x37` of E4M3, the arguments from `1 / 4` to `0.9375`, the binary32
result of `ndtri` passes `throughChecked`. -/
theorem ndtri_sixteen_words :
    (List.range' 0x28 16).all (fun word =>
      throughChecked FloatFormat.e4m3 FloatFormat.binary32 (fun y => ndtriChecked y)
        (Model.ofNatBits word)) = true := by
  decide +kernel

/-- In E4M3, `ndtri (1 / 4)` computed in binary32 and rounded back is `ndtri (1 / 4)` rounded
once, a negative number. -/
theorem ndtri_quarter_e4m3 :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.ndtri ((1 / 4 : ℚ) : ℝ)) true
      (through FloatFormat.e4m3 FloatFormat.binary32 (fun y => ndtri y)
        (Model.ofNatBits 0x28)) := by
  have hq : toRat? (Model.ofNatBits 0x28 : Model FloatFormat.e4m3) = some (1 / 4) := by
    decide +kernel
  have h := through_ndtri_roundsTo (wide := FloatFormat.binary32) (by decide) (by decide)
    (by decide) hq (by norm_num) (by norm_num) (by decide +kernel)
  rwa [decide_eq_true (by norm_num)] at h

/-! ## Values -/

/-- In E4M3, `erf 1 = 0.8125` and `erfc 1 = 0.15625`, the words nearest to `0.8427` and
`0.1573`, and `erf` returns a zero with its sign. -/
example :
    through FloatFormat.e4m3 FloatFormat.binary32 (fun y => erf y) (Model.ofNatBits 0x38) =
        Model.ofNatBits 0x35 ∧
      through FloatFormat.e4m3 FloatFormat.binary32 (fun y => erfc y) (Model.ofNatBits 0x38) =
        Model.ofNatBits 0x22 ∧
      through FloatFormat.e4m3 FloatFormat.binary32 (fun y => erf y) (Model.ofNatBits 0x80) =
        Model.ofNatBits 0x80 := by
  decide +kernel

-- The theorems rest on the three standard axioms only.
run_cmd do
  for name in [``through_erf_roundsTo, ``through_erfc_roundsTo,
      ``LimitRounding.through_unary_roundsTo, ``through_roundsTo_of_throughChecked,
      ``throughChecked_of_isFinite_of_not_mem, ``erf_sixteen_words,
      ``erf_one_e4m3, ``through_erfInv_roundsTo, ``erfInv_sixteen_words, ``erfInv_half_e4m3,
      ``through_ndtr_roundsTo, ``ndtr_sixteen_words, ``ndtr_largest_words,
      ``through_ndtri_roundsTo, ``ndtri_sixteen_words, ``ndtri_quarter_e4m3] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Conformance.BinaryInterchange.ErfThrough
