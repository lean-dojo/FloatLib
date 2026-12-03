/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.GammaThrough

/-!
# The logarithm of the gamma function of E4M3, through binary32

An 8-bit format takes `lgamma` from binary32: convert the argument, apply `Model.lgamma` there,
round the result back. This module checks sixteen words of E4M3 in Lean's kernel, the arguments
from `0.5` to `0.9375`, and states what the check gives at one of them. The check at all 256
words of E4M3, E5M2, E4M3FNUZ and E5M2FNUZ, with the statements for every finite argument that
is not a pole, is `FloatLibTests.Exhaustive.GammaThrough` in the exhaustive tier.

* At the sixteen words the binary32 result is finite and certified, and it passes the
  single-rounding check.
* So `lgamma (1 / 2)` in E4M3 through binary32 is `Numerics.lgamma (1 / 2)` rounded once.
* Values in E4M3: `lgamma 0.5 = 0.5625`, the nearest of its words to `0.5724`, `lgamma 1 = +0`,
  and the NaN at zero, where the format has no infinity.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.GammaThrough

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open Model

/-- At the words `0x30` to `0x3F` of E4M3, the arguments from `0.5` to `0.9375`, the binary32
result of `lgamma` is finite and certified, and it passes the single-rounding check. -/
theorem lgamma_sixteen_words :
    (List.range' 0x30 16).all (fun word =>
      (lgammaChecked (cast FloatFormat.e4m3 FloatFormat.binary32 (Model.ofNatBits word))).2 &&
        isFinite (lgamma (cast FloatFormat.e4m3 FloatFormat.binary32 (Model.ofNatBits word))) &&
        roundsOnce FloatFormat.binary32 FloatFormat.e4m3
          (lgamma (cast FloatFormat.e4m3 FloatFormat.binary32 (Model.ofNatBits word)))) =
      true := by
  decide +kernel

/-- In E4M3, `lgamma (1 / 2)` computed in binary32 and rounded back is `Numerics.lgamma (1 / 2)`
rounded once: the binary32 result is certified, and its two neighbours round alike in E4M3. -/
theorem lgamma_half_e4m3 :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.lgamma ((1 / 2 : ℚ) : ℝ))
      (decide (FloatLib.Numerics.lgamma ((1 / 2 : ℚ) : ℝ) < 0))
      (through FloatFormat.e4m3 FloatFormat.binary32 (fun y => lgamma y)
        (Model.ofNatBits 0x30)) := by
  have hq : toRat? (cast FloatFormat.e4m3 FloatFormat.binary32 (Model.ofNatBits 0x30)) =
      some (1 / 2) := by decide +kernel
  have hchecked : lgammaChecked
      (cast FloatFormat.e4m3 FloatFormat.binary32 (Model.ofNatBits 0x30)) =
        (Model.ofNatBits 0x3F128682, true) := by decide +kernel
  have honce : roundsOnce FloatFormat.binary32 FloatFormat.e4m3
      (Model.ofNatBits 0x3F128682 : Model FloatFormat.binary32) = true := by decide +kernel
  have hpole : ∀ m : ℕ, (1 / 2 : ℚ) ≠ -(m : ℚ) := fun m h => by
    linarith [Nat.cast_nonneg (α := ℚ) m]
  have hwide := lgamma_roundsTo (fmt := FloatFormat.binary32) (by decide) hq hpole .nearest
    (by rw [lgammaCertified, hchecked])
  rw [lgamma, hchecked] at hwide
  have hresult : through FloatFormat.e4m3 FloatFormat.binary32 (fun y => lgamma y)
      (Model.ofNatBits 0x30) = cast FloatFormat.binary32 FloatFormat.e4m3
        (Model.ofNatBits 0x3F128682) := by
    rw [through, lgamma, hchecked]
  rw [hresult]
  exact cast_roundsTo_of_roundsOnce (by decide) (by decide) hwide (by decide +kernel) honce

/-- At the same sixteen words the binary32 result of `digamma` passes `throughChecked`, and in
E4M3 `ψ (1 / 2) = -2`, the word nearest to `-1.9635`. -/
theorem digamma_sixteen_words :
    (List.range' 0x30 16).all (fun word =>
      throughChecked FloatFormat.e4m3 FloatFormat.binary32 (fun y => digammaChecked y)
        (Model.ofNatBits word)) = true ∧
      through FloatFormat.e4m3 FloatFormat.binary32 (fun y => digamma y) (Model.ofNatBits 0x30) =
        Model.ofNatBits 0xC0 := by
  decide +kernel

/-- In E4M3, `digamma (1 / 2)` computed in binary32 and rounded back is `Numerics.digamma (1 / 2)`
rounded once. -/
theorem digamma_half_e4m3 :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.digamma ((1 / 2 : ℚ) : ℝ))
      (decide (FloatLib.Numerics.digamma ((1 / 2 : ℚ) : ℝ) < 0))
      (through FloatFormat.e4m3 FloatFormat.binary32 (fun y => digamma y)
        (Model.ofNatBits 0x30)) := by
  have hq : toRat? (Model.ofNatBits 0x30 : Model FloatFormat.e4m3) = some (1 / 2) := by
    decide +kernel
  have hpole : ∀ m : ℕ, (1 / 2 : ℚ) ≠ -(m : ℚ) := fun m h => by
    linarith [Nat.cast_nonneg (α := ℚ) m]
  exact through_digamma_roundsTo (by decide) (by decide) (by decide) hq hpole
    (by decide +kernel)

/-! ## Values -/

/-- In E4M3, `lgamma 0.5 = 0.5625`, the word nearest to `0.5724`, `lgamma 1 = +0`, and the
result at zero is the NaN `0x7F`: the format has no infinity. -/
example :
    through FloatFormat.e4m3 FloatFormat.binary32 (fun y => lgamma y) (Model.ofNatBits 0x30) =
        Model.ofNatBits 0x31 ∧
      through FloatFormat.e4m3 FloatFormat.binary32 (fun y => lgamma y) (Model.ofNatBits 0x38) =
        Model.ofNatBits 0x00 ∧
      through FloatFormat.e4m3 FloatFormat.binary32 (fun y => lgamma y) (Model.ofNatBits 0x00) =
        Model.ofNatBits 0x7F := by
  decide +kernel

-- The theorems rest on the three standard axioms only.
run_cmd do
  for name in [``through_lgamma_roundsTo, ``LimitRounding.through_unary_roundsTo,
      ``isFinite_of_not_mem_throughNonfinite, ``lgamma_sixteen_words, ``lgamma_half_e4m3,
      ``through_digamma_roundsTo, ``digamma_sixteen_words, ``digamma_half_e4m3] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Conformance.BinaryInterchange.GammaThrough
