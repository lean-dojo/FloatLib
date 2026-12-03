/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.Rounding.DirectedRange
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.MixedError.Attribute
public import FloatLib.Floats.Formats.BinaryInterchange.Complex.Elementary.PartsProof

/-!
# Accuracy of a correctly rounded complex function

A correctly rounded complex function delivers `Exact.round`: each part of its exact result
rounded once (`exp_eq`, `log_eq`, `tanh_eq`, `asin_eq`, `pow_eq` and their peers). This module
turns that equality into the value of the result and into error bounds, for every function at
once.

`roundedValue fmt w mode` is the complex number whose parts are the grid roundings of the parts
of `w` in the direction `mode`. For every format descriptor and every direction, with
`u = Model.unitRoundoffIn fmt mode` and `η = Model.underflowErrorIn fmt mode`:

* each part is within `u` times the magnitude of the exact part plus `η`
  (`abs_roundedValue_sub_le`);
* normwise, `‖roundedValue fmt w mode - w‖ ≤ u ‖w‖ + √2 η` (`norm_roundedValue_sub_le`). The
  relative constant is that of one real rounding, because each part is rounded on its own.

The executable result denotes `roundedValue`:

* `Exact.round_finite_toComplex`: in every direction, when both exact parts are at most the
  largest finite magnitude, the result is finite and denotes `roundedValue`;
* `Exact.toComplex_round_of_isFinite`: to nearest, in a format whose overflow result is not
  finite, every finite result denotes `roundedValue`, with no premise on the exact parts.
  `Exact.toReal_round_re` and `Exact.toReal_round_im` say so for one finite part.

`Exact.abs_toComplex_round_sub_le` and `Exact.norm_toComplex_round_sub_le` are the two bounds for
a finite result to nearest. With `exp_eq` and `expExact_value`, say, the second one reads
`‖toComplex (exp z) - Complex.exp (toComplex z)‖ ≤ u ‖Complex.exp (toComplex z)‖ + √2 η`.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace ExecComplex

open Model (unitRoundoffIn underflowErrorIn roundAt)

noncomputable section

variable {fmt : FloatFormat}

/-- Each part of the complex number `w` rounded once to the grid of `fmt`, in the direction
`mode`. -/
def roundedValue (fmt : FloatFormat) (w : ℂ) (mode : Model.IEEERoundingMode := .nearest) : ℂ :=
  ⟨roundAt fmt w.re mode, roundAt fmt w.im mode⟩

/-- Each part of a complex number rounded once is within the unit roundoff of the direction
times the magnitude of the exact part, plus its underflow allowance. -/
theorem abs_roundedValue_sub_le (fmt : FloatFormat) (w : ℂ)
    (mode : Model.IEEERoundingMode := .nearest) :
    |(roundedValue fmt w mode).re - w.re| ≤
        unitRoundoffIn fmt mode * |w.re| + underflowErrorIn fmt mode ∧
      |(roundedValue fmt w mode).im - w.im| ≤
        unitRoundoffIn fmt mode * |w.im| + underflowErrorIn fmt mode :=
  ⟨Model.abs_roundAt_sub_le_mode fmt w.re mode, Model.abs_roundAt_sub_le_mode fmt w.im mode⟩

/--
**Normwise accuracy of one rounding of each part.** For every format descriptor and every
direction, `‖roundedValue fmt w mode - w‖ ≤ u ‖w‖ + √2 η` with the unit roundoff `u` and the
underflow allowance `η` of the direction.
-/
theorem norm_roundedValue_sub_le (fmt : FloatFormat) (w : ℂ)
    (mode : Model.IEEERoundingMode := .nearest) :
    ‖roundedValue fmt w mode - w‖ ≤
      unitRoundoffIn fmt mode * ‖w‖ + √2 * underflowErrorIn fmt mode := by
  have hu := (Model.mixedError_roundAt_mode fmt w.re mode).r_nonneg
  have hη := (Model.mixedError_roundAt_mode fmt w.re mode).a_nonneg
  obtain ⟨hre, him⟩ := abs_roundedValue_sub_le fmt w mode
  generalize unitRoundoffIn fmt mode = u at hu hre him ⊢
  generalize underflowErrorIn fmt mode = η at hη hre him ⊢
  have hroot : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnorm : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  have hsum : |w.re| + |w.im| ≤ √2 * ‖w‖ := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, hroot, hnorm]
    nlinarith [sq_nonneg (|w.re| - |w.im|), sq_abs w.re, sq_abs w.im]
  have hsqre := pow_le_pow_left₀ (abs_nonneg _) hre 2
  have hsqim := pow_le_pow_left₀ (abs_nonneg _) him 2
  rw [sq_abs] at hsqre hsqim
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_iff]
  refine ⟨add_nonneg (mul_nonneg hu (norm_nonneg w)) (mul_nonneg (Real.sqrt_nonneg 2) hη), ?_⟩
  calc (roundedValue fmt w mode - w).re ^ 2 + (roundedValue fmt w mode - w).im ^ 2
      ≤ (u * |w.re| + η) ^ 2 + (u * |w.im| + η) ^ 2 := add_le_add hsqre hsqim
    _ = u ^ 2 * (|w.re| ^ 2 + |w.im| ^ 2) + 2 * (u * η) * (|w.re| + |w.im|) + 2 * η ^ 2 := by
        ring
    _ = u ^ 2 * ‖w‖ ^ 2 + 2 * (u * η) * (|w.re| + |w.im|) + √2 ^ 2 * η ^ 2 := by
        rw [sq_abs, sq_abs, ← hnorm, hroot]
    _ ≤ u ^ 2 * ‖w‖ ^ 2 + 2 * (u * η) * (√2 * ‖w‖) + √2 ^ 2 * η ^ 2 := by
        gcongr
    _ = (u * ‖w‖ + √2 * η) ^ 2 := by ring

namespace Exact

/--
**The value of a correctly rounded result within the range.** For every format descriptor and
every direction, when both parts of the exact result are at most the largest finite magnitude,
the rounded result is finite and each part denotes the grid rounding of the exact part.
-/
theorem round_finite_toComplex (fmt : FloatFormat) (mode : Model.IEEERoundingMode) (e : Exact)
    (hre : |e.value.re| ≤ Model.toReal (Model.posMaxFinite fmt))
    (him : |e.value.im| ≤ Model.toReal (Model.posMaxFinite fmt)) :
    isFinite (e.round fmt mode) = true ∧
      toComplex (e.round fmt mode) = roundedValue fmt e.value mode := by
  obtain ⟨hfre, hvre⟩ := Model.roundReal_finite_roundAt mode hre e.reZero
  obtain ⟨hfim, hvim⟩ := Model.roundReal_finite_roundAt mode him e.imZero
  exact ⟨(isFinite_eq_true_iff _).2 ⟨hfre, hfim⟩, Complex.ext hvre hvim⟩

/-- The real part of a correctly rounded result is finite when the exact real part is at most
the largest finite magnitude, in every direction and for every format descriptor. -/
theorem isFinite_round_re (mode : Model.IEEERoundingMode) (e : Exact)
    (hre : |e.value.re| ≤ Model.toReal (Model.posMaxFinite fmt)) :
    Model.isFinite (e.round fmt mode).re = true :=
  (Model.roundReal_finite_roundAt mode hre e.reZero).1

/-- The imaginary part of a correctly rounded result is finite when the exact imaginary part is
at most the largest finite magnitude. -/
theorem isFinite_round_im (mode : Model.IEEERoundingMode) (e : Exact)
    (him : |e.value.im| ≤ Model.toReal (Model.posMaxFinite fmt)) :
    Model.isFinite (e.round fmt mode).im = true :=
  (Model.roundReal_finite_roundAt mode him e.imZero).1

/-- To nearest, in a format whose overflow result is not finite, a finite real part of a
correctly rounded result denotes the grid rounding of the exact real part, whatever the
imaginary part is. -/
theorem toReal_round_re (hfmt : fmt.encoding ≠ .finite) {mode : Model.IEEERoundingMode}
    (hmode : mode = .nearest ∨ mode = .nearestAway) (e : Exact)
    (hfinite : Model.isFinite (e.round fmt mode).re = true) :
    Model.toReal (e.round fmt mode).re = roundAt fmt e.value.re mode :=
  Model.toReal_roundReal_of_isFinite hfmt hmode hfinite

/-- To nearest, in a format whose overflow result is not finite, a finite imaginary part of a
correctly rounded result denotes the grid rounding of the exact imaginary part. -/
theorem toReal_round_im (hfmt : fmt.encoding ≠ .finite) {mode : Model.IEEERoundingMode}
    (hmode : mode = .nearest ∨ mode = .nearestAway) (e : Exact)
    (hfinite : Model.isFinite (e.round fmt mode).im = true) :
    Model.toReal (e.round fmt mode).im = roundAt fmt e.value.im mode :=
  Model.toReal_roundReal_of_isFinite hfmt hmode hfinite

/--
**The value of a finite correctly rounded result, to nearest.** In a format whose overflow
result is not finite, as every IEEE format, each part of a finite result denotes the grid
rounding of the exact part.
-/
theorem toComplex_round_of_isFinite (hfmt : fmt.encoding ≠ .finite)
    {mode : Model.IEEERoundingMode} (hmode : mode = .nearest ∨ mode = .nearestAway) (e : Exact)
    (hfinite : isFinite (e.round fmt mode) = true) :
    toComplex (e.round fmt mode) = roundedValue fmt e.value mode := by
  obtain ⟨hre, him⟩ := (isFinite_eq_true_iff _).1 hfinite
  exact Complex.ext (toReal_round_re hfmt hmode e hre) (toReal_round_im hfmt hmode e him)

/-- Each part of a finite correctly rounded result, to nearest, is within the unit roundoff
times the magnitude of the exact part, plus the underflow allowance. -/
theorem abs_toComplex_round_sub_le (hfmt : fmt.encoding ≠ .finite)
    {mode : Model.IEEERoundingMode} (hmode : mode = .nearest ∨ mode = .nearestAway) (e : Exact)
    (hfinite : isFinite (e.round fmt mode) = true) :
    |(toComplex (e.round fmt mode)).re - e.value.re| ≤
        unitRoundoffIn fmt mode * |e.value.re| + underflowErrorIn fmt mode ∧
      |(toComplex (e.round fmt mode)).im - e.value.im| ≤
        unitRoundoffIn fmt mode * |e.value.im| + underflowErrorIn fmt mode := by
  rw [toComplex_round_of_isFinite hfmt hmode e hfinite]
  exact abs_roundedValue_sub_le fmt e.value mode

/--
**Normwise accuracy of a correctly rounded complex function.** A finite result to nearest is
within `u ‖w‖ + √2 η` of the exact result `w`.
-/
theorem norm_toComplex_round_sub_le (hfmt : fmt.encoding ≠ .finite)
    {mode : Model.IEEERoundingMode} (hmode : mode = .nearest ∨ mode = .nearestAway) (e : Exact)
    (hfinite : isFinite (e.round fmt mode) = true) :
    ‖toComplex (e.round fmt mode) - e.value‖ ≤
      unitRoundoffIn fmt mode * ‖e.value‖ + √2 * underflowErrorIn fmt mode := by
  rw [toComplex_round_of_isFinite hfmt hmode e hfinite]
  exact norm_roundedValue_sub_le fmt e.value mode

end Exact

end

end ExecComplex
end FloatLib.Floats.Formats.BinaryInterchange
