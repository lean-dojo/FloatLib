/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLib.Tactic.Roundoff.Extension
public meta import FloatLib.Util.Declaration
public import FloatLib.Floats.Formats.BinaryInterchange.Complex.Elementary.Accuracy
public import FloatLib.Floats.Formats.BinaryInterchange.Complex.Elementary.SigmoidProof
public import FloatLib.Floats.Formats.BinaryInterchange.Complex.Elementary.PowerProof
public import FloatLib.Floats.Formats.BinaryInterchange.Complex.Elementary.ValueProof
public import FloatLib.Numerics.ErrorBound.Algebra
public import FloatLib.Numerics.MixedError.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# `roundoff` rules for the complex elementary functions

`Complex.Roundoff` reads the components of the complex arithmetic. This module reads the
components of the correctly rounded functions whose parts are real elementary functions of the
parts of the argument. For an IEEE descriptor and a finite argument `a + i b` that meets the
condition listed with the function, a finite part of the result is the part of the exact result
rounded once to nearest even:

* `exp`: `exp a * cos b` and `exp a * sin b`, and `expm1` the same with `exp a * cos b - 1`;
* `sinh`: `sinh a * cos b` and `cosh a * sin b`, and `cosh`: `cosh a * cos b` and
  `sinh a * sin b`;
* `sin`: `sin a * cosh b` and `cos a * sinh b`, and `cos`: `cos a * cosh b` and
  `-(sin a * sinh b)`;
* `tanh`: `sinh 2a / (cosh 2a + cos 2b)` and `sin 2b / (cosh 2a + cos 2b)`, and `tan`:
  `sin 2a / (cos 2a + cosh 2b)` and `sinh 2b / (cos 2a + cosh 2b)`. Neither denominator vanishes
  at a finite argument, whose parts are rational;
* `sigmoid`: `(1 + sinh a / (cosh a + cos b)) / 2` and `sin b / (cosh a + cos b) / 2`;
* `sqrt`, off the closed negative real axis (`0 < a` or `b ≠ 0`): `p` and `b / (2 p)` with
  `p = √((√(a a + b b) + a) / 2)`, and `rsqrt` there: `p / √(a a + b b)` and
  `-(b / (2 p) / √(a a + b b))`. These forms do not read the sign bit of `b`, and `p` is
  positive off the axis;
* `log`, off that axis: `log (a a + b b) / 2` and the principal argument `Complex.arg ⟨a, b⟩`,
  and `log1p` the same at `1 + a + i b`;
* `pow z w` with a certificate (`powCertified z w = true`) and the base off that axis:
  `exp (c L - d θ) cos (d L + c θ)` and `exp (c L - d θ) sin (d L + c θ)` for the exponent
  `c + i d`, with `L` and `θ` the two parts of the logarithm of the base.

Each function has four rules: `toReal_exp_re` and `toReal_exp_im` state a finite part as that
rounding, and `isFinite_exp_re` and `isFinite_exp_im` prove a part finite when the exact part is
at most the largest finite magnitude. The side of a cut and the certificate of a power are
premises, which `roundoff` keeps as conditions of its bound.

The reference is a real expression of the parts of the argument. So `roundoff` bounds the
rounding by half an ulp and propagates the error of a computed argument through the real
functions, as it does for a scalar program: `rsqrt (1 - z * z)`, `exp (x * y)` and
`pow z (w - 1)` are bounded like `1 + tan z * tan z`. `arg_error` is the propagation rule of the
principal argument in the right half-plane, where it is Lipschitz with the reciprocal of the
smaller real part (`abs_arg_sub_arg_le`), and `mixedError_arg` is its mixed form.

The inverse sines, cosines and tangents have no rule here. Their finite parts are one rounding
of the parts of their exact results all the same (`Exact.toReal_round_re` with `asin_eq` and its
peers).
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.ExecComplex

open FloatLib.Numerics

variable {fmt : FloatFormat} {z : ExecComplex fmt}

/-! ## The parts of the exact results -/

/-- The parts of the complex exponential. -/
theorem exp_mk (a b : ℝ) :
    Complex.exp ⟨a, b⟩ = ⟨Real.exp a * Real.cos b, Real.exp a * Real.sin b⟩ :=
  Complex.ext (Complex.exp_re _) (Complex.exp_im _)

/-- The parts of the complex sine. -/
theorem sin_mk (a b : ℝ) :
    Complex.sin ⟨a, b⟩ = ⟨Real.sin a * Real.cosh b, Real.cos a * Real.sinh b⟩ := by
  have h := Complex.sinh_mul_I ⟨a, b⟩
  rw [show (⟨a, b⟩ : ℂ) * Complex.I = ⟨-b, a⟩ by apply Complex.ext <;> simp, sinh_mk] at h
  have hre := congrArg Complex.im h
  have him := congrArg Complex.re h
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_sub, add_zero, Real.cosh_neg, Real.sinh_neg] at hre him
  apply Complex.ext
  · rw [← hre]
    ring
  · linear_combination him

/-- The parts of the complex cosine. -/
theorem cos_mk (a b : ℝ) :
    Complex.cos ⟨a, b⟩ = ⟨Real.cos a * Real.cosh b, -(Real.sin a * Real.sinh b)⟩ := by
  rw [← Complex.cosh_mul_I, show (⟨a, b⟩ : ℂ) * Complex.I = ⟨-b, a⟩ by apply Complex.ext <;> simp,
    cosh_mk, Real.cosh_neg, Real.sinh_neg]
  apply Complex.ext <;> simp <;> ring

/-- The parts of the complex tangent, where the denominator does not vanish. -/
theorem tan_mk (a b : ℝ) (hD : Real.cos (2 * a) + Real.cosh (2 * b) ≠ 0) :
    Complex.tan ⟨a, b⟩ = ⟨Real.sin (2 * a) / (Real.cos (2 * a) + Real.cosh (2 * b)),
      Real.sinh (2 * b) / (Real.cos (2 * a) + Real.cosh (2 * b))⟩ := by
  have hD' : Real.cosh (2 * -b) + Real.cos (2 * a) ≠ 0 := by
    rwa [mul_neg, Real.cosh_neg, add_comm]
  have h := Complex.tanh_mul_I ⟨a, b⟩
  rw [show (⟨a, b⟩ : ℂ) * Complex.I = ⟨-b, a⟩ by apply Complex.ext <;> simp, tanh_mk _ _ hD'] at h
  have hre := congrArg Complex.im h
  have him := congrArg Complex.re h
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_sub, add_zero, TanhComparison.re, TanhComparison.im, mul_neg, Real.cosh_neg,
    Real.sinh_neg, neg_div] at hre him
  apply Complex.ext
  · rw [← hre, add_comm]
  · rw [show (Complex.tan ⟨a, b⟩).im = Real.sinh (2 * b) / (Real.cosh (2 * b) + Real.cos (2 * a))
      by linear_combination him, add_comm]

/-- The denominator of the hyperbolic tangent does not vanish at a finite argument: its parts
are rational. -/
theorem cosh_add_cos_ne_zero (hz : isFinite z = true) :
    Real.cosh (2 * Model.toReal z.re) + Real.cos (2 * Model.toReal z.im) ≠ 0 := by
  obtain ⟨a, b, ha, hb, -⟩ := exists_toRat?_of_isFinite hz
  rw [Model.Algebraic.toReal_of_toRat?_eq_some ha, Model.Algebraic.toReal_of_toRat?_eq_some hb]
  exact cosh_add_cos_ratCast_ne_zero a b

/-- The parts of the exact exponential at a finite argument. -/
theorem expExact_parts (hz : isFinite z = true) :
    (expExact z).value = ⟨Real.exp (Model.toReal z.re) * Real.cos (Model.toReal z.im),
      Real.exp (Model.toReal z.re) * Real.sin (Model.toReal z.im)⟩ :=
  (expExact_value hz).trans (exp_mk _ _)

/-- The parts of the exact `exp z - 1` at a finite argument. -/
theorem expm1Exact_parts (hz : isFinite z = true) :
    (expm1Exact z).value = ⟨Real.exp (Model.toReal z.re) * Real.cos (Model.toReal z.im) - 1,
      Real.exp (Model.toReal z.re) * Real.sin (Model.toReal z.im)⟩ := by
  rw [expm1Exact_value hz, toComplex, exp_mk]
  apply Complex.ext <;> simp

/-- The parts of the exact hyperbolic sine at a finite argument. -/
theorem sinhExact_parts (hz : isFinite z = true) :
    (sinhExact z).value = ⟨Real.sinh (Model.toReal z.re) * Real.cos (Model.toReal z.im),
      Real.cosh (Model.toReal z.re) * Real.sin (Model.toReal z.im)⟩ :=
  (sinhExact_value hz).trans (sinh_mk _ _)

/-- The parts of the exact hyperbolic cosine at a finite argument. -/
theorem coshExact_parts (hz : isFinite z = true) :
    (coshExact z).value = ⟨Real.cosh (Model.toReal z.re) * Real.cos (Model.toReal z.im),
      Real.sinh (Model.toReal z.re) * Real.sin (Model.toReal z.im)⟩ :=
  (coshExact_value hz).trans (cosh_mk _ _)

/-- The parts of the exact sine at a finite argument. -/
theorem sinExact_parts (hz : isFinite z = true) :
    (sinExact z).value = ⟨Real.sin (Model.toReal z.re) * Real.cosh (Model.toReal z.im),
      Real.cos (Model.toReal z.re) * Real.sinh (Model.toReal z.im)⟩ :=
  (sinExact_value hz).trans (sin_mk _ _)

/-- The parts of the exact cosine at a finite argument. -/
theorem cosExact_parts (hz : isFinite z = true) :
    (cosExact z).value = ⟨Real.cos (Model.toReal z.re) * Real.cosh (Model.toReal z.im),
      -(Real.sin (Model.toReal z.re) * Real.sinh (Model.toReal z.im))⟩ :=
  (cosExact_value hz).trans (cos_mk _ _)

/-- The parts of the exact hyperbolic tangent at a finite argument. -/
theorem tanhExact_parts (hz : isFinite z = true) :
    (tanhExact z).value =
      ⟨Real.sinh (2 * Model.toReal z.re) /
          (Real.cosh (2 * Model.toReal z.re) + Real.cos (2 * Model.toReal z.im)),
        Real.sin (2 * Model.toReal z.im) /
          (Real.cosh (2 * Model.toReal z.re) + Real.cos (2 * Model.toReal z.im))⟩ :=
  (tanhExact_value hz).trans (tanh_mk _ _ (cosh_add_cos_ne_zero hz))

/-- The parts of the exact tangent at a finite argument. -/
theorem tanExact_parts (hz : isFinite z = true) :
    (tanExact z).value =
      ⟨Real.sin (2 * Model.toReal z.re) /
          (Real.cos (2 * Model.toReal z.re) + Real.cosh (2 * Model.toReal z.im)),
        Real.sinh (2 * Model.toReal z.im) /
          (Real.cos (2 * Model.toReal z.re) + Real.cosh (2 * Model.toReal z.im))⟩ := by
  refine (tanExact_value hz).trans (tan_mk _ _ ?_)
  have h := cosh_add_cos_ne_zero (isFinite_mulI hz)
  rw [mulI, Model.toReal_neg _ ((isFinite_eq_true_iff z).1 hz).2, mul_neg, Real.cosh_neg] at h
  rwa [add_comm]

/-! ## Roots, the logarithm and the power off the cut -/

/-- The modulus of a complex number in its parts. -/
private theorem norm_mk (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ = √(a * a + b * b) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, sq, sq]

/-- Off the closed negative real axis, `|z| + Re z` is positive. -/
private theorem sqrt_add_pos {a b : ℝ} (hcut : 0 < a ∨ b ≠ 0) : 0 < √(a * a + b * b) + a := by
  rcases hcut with ha | hb
  · exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) ha
  · have hlt : |a| < √(a * a + b * b) := by
      rw [Real.lt_sqrt (abs_nonneg a), sq_abs]
      nlinarith [mul_self_pos.mpr hb]
    linarith [neg_abs_le a]

/-- The parts of the principal square root off the closed negative real axis: `p + i b / (2 p)`
with `p = √((|z| + a) / 2)`, which is positive there. -/
theorem cpow_inv_two_mk {a b : ℝ} (hcut : 0 < a ∨ b ≠ 0) :
    (⟨a, b⟩ : ℂ) ^ (2⁻¹ : ℂ) =
      ⟨√((√(a * a + b * b) + a) / 2), b / (2 * √((√(a * a + b * b) + a) / 2))⟩ := by
  have hroot : 0 < √((√(a * a + b * b) + a) / 2) :=
    Real.sqrt_pos.mpr (by linarith [sqrt_add_pos hcut])
  have hre : ((⟨a, b⟩ : ℂ) ^ (2⁻¹ : ℂ)).re = √((√(a * a + b * b) + a) / 2) := by
    rw [Complex.cpow_inv_two_re, norm_mk]
  have hsq : ((⟨a, b⟩ : ℂ) ^ (2⁻¹ : ℂ)) ^ 2 = ⟨a, b⟩ := Complex.cpow_ofNat_inv_pow _ 2
  have him := congrArg Complex.im hsq
  rw [sq, Complex.mul_im, hre] at him
  apply Complex.ext
  · exact hre
  · rw [eq_div_iff (by positivity)]
    linear_combination him

/-- The parts of the reciprocal of the principal square root off the closed negative real
axis. -/
theorem inv_cpow_inv_two_mk {a b : ℝ} (hcut : 0 < a ∨ b ≠ 0) :
    ((⟨a, b⟩ : ℂ) ^ (2⁻¹ : ℂ))⁻¹ =
      ⟨√((√(a * a + b * b) + a) / 2) / √(a * a + b * b),
        -(b / (2 * √((√(a * a + b * b) + a) / 2)) / √(a * a + b * b))⟩ := by
  have hsq : ((⟨a, b⟩ : ℂ) ^ (2⁻¹ : ℂ)) ^ 2 = ⟨a, b⟩ := Complex.cpow_ofNat_inv_pow _ 2
  have hnormSq : Complex.normSq ((⟨a, b⟩ : ℂ) ^ (2⁻¹ : ℂ)) = √(a * a + b * b) := by
    have h := congrArg Complex.normSq hsq
    rw [map_pow, Complex.normSq_mk a b] at h
    rw [← h, Real.sqrt_sq (Complex.normSq_nonneg _)]
  apply Complex.ext
  · rw [Complex.inv_re, hnormSq, cpow_inv_two_mk hcut]
  · rw [Complex.inv_im, hnormSq, cpow_inv_two_mk hcut, neg_div]

/-- A finite argument with a positive real part or a nonzero imaginary part is off the branch
cut of the principal root and logarithm. -/
private theorem arg_ne_pi (hcut : 0 < Model.toReal z.re ∨ Model.toReal z.im ≠ 0) :
    (toComplex z).arg ≠ Real.pi := by
  rw [Ne, Complex.arg_eq_pi_iff]
  rintro ⟨hre, him⟩
  rcases hcut with h | h
  · exact absurd hre (not_lt.mpr h.le)
  · exact h him

/-- Such an argument is not zero. -/
private theorem ne_zero (hcut : 0 < Model.toReal z.re ∨ Model.toReal z.im ≠ 0) :
    toComplex z ≠ 0 := by
  intro hzero
  rcases hcut with h | h
  · exact absurd (congrArg Complex.re hzero) h.ne'
  · exact h (congrArg Complex.im hzero)

/-- The parts of the exact square root at a finite argument off the closed negative real
axis. -/
theorem sqrtExact_parts (hz : isFinite z = true)
    (hcut : 0 < Model.toReal z.re ∨ Model.toReal z.im ≠ 0) :
    (sqrtExact z).value =
      ⟨√((√(Model.toReal z.re * Model.toReal z.re + Model.toReal z.im * Model.toReal z.im) +
          Model.toReal z.re) / 2),
        Model.toReal z.im / (2 * √((√(Model.toReal z.re * Model.toReal z.re +
          Model.toReal z.im * Model.toReal z.im) + Model.toReal z.re) / 2))⟩ :=
  (sqrtExact_value hz (Or.inr (arg_ne_pi hcut))).trans (cpow_inv_two_mk hcut)

/-- The parts of the exact reciprocal square root at a finite argument off the closed negative
real axis. -/
theorem rsqrtExact_parts (hz : isFinite z = true)
    (hcut : 0 < Model.toReal z.re ∨ Model.toReal z.im ≠ 0) :
    (rsqrtExact z).value =
      ⟨√((√(Model.toReal z.re * Model.toReal z.re + Model.toReal z.im * Model.toReal z.im) +
          Model.toReal z.re) / 2) /
          √(Model.toReal z.re * Model.toReal z.re + Model.toReal z.im * Model.toReal z.im),
        -(Model.toReal z.im / (2 * √((√(Model.toReal z.re * Model.toReal z.re +
          Model.toReal z.im * Model.toReal z.im) + Model.toReal z.re) / 2)) /
          √(Model.toReal z.re * Model.toReal z.re + Model.toReal z.im * Model.toReal z.im))⟩ :=
  (rsqrtExact_value hz (Or.inr (arg_ne_pi hcut))).trans (inv_cpow_inv_two_mk hcut)

/-- The parts of the exact logarithm at a finite argument off the closed negative real axis:
the logarithm of the modulus and the principal argument. -/
theorem logExact_parts (hz : isFinite z = true)
    (hcut : 0 < Model.toReal z.re ∨ Model.toReal z.im ≠ 0) :
    (logExact z).value =
      ⟨Real.log (Model.toReal z.re * Model.toReal z.re + Model.toReal z.im * Model.toReal z.im) /
          2,
        Complex.arg ⟨Model.toReal z.re, Model.toReal z.im⟩⟩ := by
  rw [logExact_value hz (Or.inr (arg_ne_pi hcut))]
  apply Complex.ext
  · rw [Complex.log_re, toComplex, norm_mk, Real.log_sqrt
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]
  · exact Complex.log_im _

/-- The parts of the exact `log (1 + z)` at a finite argument with `1 + z` off the closed
negative real axis: the logarithm of the modulus of `1 + z` and its principal argument. -/
theorem log1pExact_parts (hz : isFinite z = true)
    (hcut : 0 < 1 + Model.toReal z.re ∨ Model.toReal z.im ≠ 0) :
    (log1pExact z).value =
      ⟨Real.log ((1 + Model.toReal z.re) * (1 + Model.toReal z.re) +
          Model.toReal z.im * Model.toReal z.im) / 2,
        Complex.arg ⟨1 + Model.toReal z.re, Model.toReal z.im⟩⟩ := by
  have hsum : 1 + toComplex z = ⟨1 + Model.toReal z.re, Model.toReal z.im⟩ := by
    apply Complex.ext <;> simp [toComplex]
  have harg : (1 + toComplex z).arg ≠ Real.pi := by
    rw [hsum, Ne, Complex.arg_eq_pi_iff]
    rintro ⟨hre, him⟩
    rcases hcut with h | h
    · exact absurd hre (not_lt.mpr h.le)
    · exact h him
  rw [log1pExact_value hz (Or.inr harg), hsum]
  apply Complex.ext
  · rw [Complex.log_re, norm_mk, Real.log_sqrt
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]
  · exact Complex.log_im _

/-- The parts of the exact power at finite arguments with the base off the closed negative real
axis: `exp (c L - d θ) cos (d L + c θ)` and `exp (c L - d θ) sin (d L + c θ)` for the exponent
`c + i d`, the logarithm `L` of the modulus of the base and its principal argument `θ`. -/
theorem powExact_parts {w : ExecComplex fmt} (hz : isFinite z = true) (hw : isFinite w = true)
    (hcut : 0 < Model.toReal z.re ∨ Model.toReal z.im ≠ 0) :
    (powExact z w).value =
      ⟨Real.exp (Model.toReal w.re *
            (Real.log (Model.toReal z.re * Model.toReal z.re +
              Model.toReal z.im * Model.toReal z.im) / 2) -
            Model.toReal w.im * Complex.arg ⟨Model.toReal z.re, Model.toReal z.im⟩) *
          Real.cos (Model.toReal w.im *
            (Real.log (Model.toReal z.re * Model.toReal z.re +
              Model.toReal z.im * Model.toReal z.im) / 2) +
            Model.toReal w.re * Complex.arg ⟨Model.toReal z.re, Model.toReal z.im⟩),
        Real.exp (Model.toReal w.re *
            (Real.log (Model.toReal z.re * Model.toReal z.re +
              Model.toReal z.im * Model.toReal z.im) / 2) -
            Model.toReal w.im * Complex.arg ⟨Model.toReal z.re, Model.toReal z.im⟩) *
          Real.sin (Model.toReal w.im *
            (Real.log (Model.toReal z.re * Model.toReal z.re +
              Model.toReal z.im * Model.toReal z.im) / 2) +
            Model.toReal w.re * Complex.arg ⟨Model.toReal z.re, Model.toReal z.im⟩)⟩ := by
  have hlog : (Complex.log (toComplex z)).re =
      Real.log (Model.toReal z.re * Model.toReal z.re + Model.toReal z.im * Model.toReal z.im) /
        2 := by
    rw [Complex.log_re, toComplex, norm_mk, Real.log_sqrt
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]
  rw [powExact_value hz hw (arg_ne_pi hcut),
    show toComplex w = ⟨Model.toReal w.re, Model.toReal w.im⟩ from rfl, cpow_mk (ne_zero hcut),
    hlog]
  rfl

/-! ## The principal argument -/

/-- The principal arguments of two points of the right half-plane differ by at most the distance
of the points over the smaller of their real parts: the argument is the imaginary part of the
logarithm, whose derivative `1 / ζ` is at most that in magnitude between the points. -/
theorem abs_arg_sub_arg_le {a b x y : ℝ} (ha : 0 < a) (hx : 0 < x) :
    |Complex.arg ⟨a, b⟩ - Complex.arg ⟨x, y⟩| ≤ (|a - x| + |b - y|) / min a x := by
  have hmin : 0 < min a x := lt_min ha hx
  have hslit (ζ : ℂ) (hζ : min a x ≤ ζ.re) : ζ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (hmin.trans_le hζ))
  have hderiv (ζ : ℂ) (hζ : min a x ≤ ζ.re) : HasDerivAt Complex.log ζ⁻¹ ζ :=
    HasStrictDerivAt.hasDerivAt (Complex.hasStrictDerivAt_log (hslit ζ hζ))
  have hbound := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := Complex.log)
    (C := (min a x)⁻¹) (s := {c : ℂ | min a x ≤ c.re})
    (fun ζ hζ => (hderiv ζ hζ).differentiableAt)
    (fun ζ hζ => by
      rw [(hderiv ζ hζ).deriv, norm_inv]
      exact inv_anti₀ hmin (le_trans hζ (Complex.re_le_norm ζ)))
    (convex_halfSpace_re_ge _) (show (⟨x, y⟩ : ℂ) ∈ {c : ℂ | min a x ≤ c.re} from min_le_right a x)
    (show (⟨a, b⟩ : ℂ) ∈ {c : ℂ | min a x ≤ c.re} from min_le_left a x)
  calc |Complex.arg ⟨a, b⟩ - Complex.arg ⟨x, y⟩|
      = |(Complex.log ⟨a, b⟩ - Complex.log ⟨x, y⟩).im| := by
        rw [Complex.sub_im, Complex.log_im, Complex.log_im]
    _ ≤ ‖Complex.log ⟨a, b⟩ - Complex.log ⟨x, y⟩‖ := Complex.abs_im_le_norm _
    _ ≤ (min a x)⁻¹ * ‖(⟨a, b⟩ : ℂ) - ⟨x, y⟩‖ := hbound
    _ ≤ (min a x)⁻¹ * (|a - x| + |b - y|) :=
        mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im _) (inv_nonneg.mpr hmin.le)
    _ = (|a - x| + |b - y|) / min a x := by rw [div_eq_inv_mul]

/-- The principal argument of a point of the right half-plane propagates the errors of its two
parts by the reciprocal of the smaller real part. With this rule `roundoff` reads the angle of
a logarithm or of a power as a function of the parts of its argument. -/
@[roundoff_rule] theorem arg_error {a b x y result reError imError localError : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hre : |a - x| ≤ reError) (him : |b - y| ≤ imError)
    (hlocal : |result - Complex.arg ⟨a, b⟩| ≤ localError) :
    |result - Complex.arg ⟨x, y⟩| ≤ (reError + imError) / min a x + localError :=
  compose_error hlocal ((abs_arg_sub_arg_le ha hx).trans
    (div_le_div_of_nonneg_right (add_le_add hre him) (lt_min ha hx).le))

/-- The principal argument in the mixed form: for a point with a positive exact real part `x`
whose computed real part has a mixed error below `x`, the argument has the absolute error of
the two parts over the lower end of the computed real part. -/
@[roundoff_rule] theorem mixedError_arg {a b x y ra aa rb ab : ℝ}
    (hre : MixedError a x ra aa) (him : MixedError b y rb ab) (hx : 0 < x)
    (hmargin : ra * x + aa < x) :
    MixedError (Complex.arg ⟨a, b⟩) (Complex.arg ⟨x, y⟩) 0
      ((ra * x + aa + (rb * |y| + ab)) / (x - (ra * x + aa))) := by
  have hlower : x - (ra * x + aa) ≤ a := by simpa [abs_of_pos hx] using hre.lower_le
  have hpositive : 0 < x - (ra * x + aa) := sub_pos.mpr hmargin
  have ha : 0 < a := hpositive.trans_le hlower
  have hmin : x - (ra * x + aa) ≤ min a x :=
    le_min hlower (by linarith [hre.a_nonneg, mul_nonneg hre.r_nonneg hx.le])
  have hbound : |a - x| + |b - y| ≤ ra * x + aa + (rb * |y| + ab) :=
    add_le_add (by simpa [abs_of_pos hx] using hre.bound) him.bound
  have hnonneg : 0 ≤ ra * x + aa + (rb * |y| + ab) :=
    (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hbound
  refine MixedError.of_abs_sub_le ((abs_arg_sub_arg_le ha hx).trans ?_)
  exact (div_le_div_of_nonneg_right hbound (lt_min ha hx).le).trans
    (div_le_div_of_nonneg_left hnonneg hpositive hmin)

/-! ## One rounding of a part -/

/-- An IEEE format has an infinity for its overflow result. -/
private theorem encoding_ne_finite (hfmt : fmt.isIEEE = true) : fmt.encoding ≠ .finite := by
  intro h
  simp [FloatFormat.isIEEE, h] at hfmt

/--
`result` has the values and the finiteness of the exact result `e` rounded once to nearest even.
A function that returns a zero argument unchanged where its exact result is zero, as `expm1` and
`log1p` do, meets this at the zero as well: only the signs of the zeros differ.
-/
private def RoundsOnce (result : ExecComplex fmt) (e : Exact) : Prop :=
  Model.toReal result.re = Model.toReal (e.round fmt .nearest).re ∧
    Model.toReal result.im = Model.toReal (e.round fmt .nearest).im ∧
    Model.isFinite result.re = Model.isFinite (e.round fmt .nearest).re ∧
    Model.isFinite result.im = Model.isFinite (e.round fmt .nearest).im

/-- A result that is the rounding has its values and its finiteness. -/
private theorem RoundsOnce.of_eq {result : ExecComplex fmt} {e : Exact}
    (h : result = e.round fmt .nearest) : RoundsOnce result e := by
  subst h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A finite zero has the values and the finiteness of the rounding of an exact zero. -/
private theorem RoundsOnce.of_zero (hz : isFinite z = true) (hzero : toComplex z = 0)
    {e : Exact} (hvalue : e.value = 0) : RoundsOnce z e := by
  obtain ⟨hre, him⟩ := (isFinite_eq_true_iff z).1 hz
  have hzre : Model.toReal z.re = 0 := congrArg Complex.re hzero
  have hzim : Model.toReal z.im = 0 := congrArg Complex.im hzero
  simp only [RoundsOnce, Exact.round, hvalue, Complex.zero_re, Complex.zero_im,
    Model.roundReal_zero, Model.toReal_zero, hzre, hzim, hre, him,
    Model.isFinite_eq_true_of_isZero_eq_true _ (Model.isZero_zero fmt _), and_self]

/-- A finite real part of a result that rounds an exact result once to nearest even is the grid
rounding of the exact real part. -/
private theorem toReal_re_of_round (hfmt : fmt.isIEEE = true) {result : ExecComplex fmt}
    {e : Exact} {x y : ℝ} (hround : RoundsOnce result e) (hvalue : e.value = ⟨x, y⟩)
    (hfinite : Model.isFinite result.re = true) :
    Model.toReal result.re = Model.roundAt fmt x := by
  rw [hround.1, Exact.toReal_round_re (encoding_ne_finite hfmt) (Or.inl rfl) e
    (hround.2.2.1 ▸ hfinite), hvalue]

/-- A finite imaginary part of a result that rounds an exact result once to nearest even is the
grid rounding of the exact imaginary part. -/
private theorem toReal_im_of_round (hfmt : fmt.isIEEE = true) {result : ExecComplex fmt}
    {e : Exact} {x y : ℝ} (hround : RoundsOnce result e) (hvalue : e.value = ⟨x, y⟩)
    (hfinite : Model.isFinite result.im = true) :
    Model.toReal result.im = Model.roundAt fmt y := by
  rw [hround.2.1, Exact.toReal_round_im (encoding_ne_finite hfmt) (Or.inl rfl) e
    (hround.2.2.2 ▸ hfinite), hvalue]

/-- The real part of a result that rounds an exact result once is finite when the exact real
part is at most the largest finite magnitude. -/
private theorem isFinite_re_of_round {result : ExecComplex fmt} {e : Exact} {x y : ℝ}
    (hround : RoundsOnce result e) (hvalue : e.value = ⟨x, y⟩)
    (hrange : |x| ≤ Model.toReal (Model.posMaxFinite fmt)) :
    Model.isFinite result.re = true := by
  rw [hround.2.2.1]
  exact Exact.isFinite_round_re .nearest e (by rwa [hvalue])

/-- The imaginary part of a result that rounds an exact result once is finite when the exact
imaginary part is at most the largest finite magnitude. -/
private theorem isFinite_im_of_round {result : ExecComplex fmt} {e : Exact} {x y : ℝ}
    (hround : RoundsOnce result e) (hvalue : e.value = ⟨x, y⟩)
    (hrange : |y| ≤ Model.toReal (Model.posMaxFinite fmt)) :
    Model.isFinite result.im = true := by
  rw [hround.2.2.2]
  exact Exact.isFinite_round_im .nearest e (by rwa [hvalue])

/--
`function_rule f (a b) : re, im := round, parts` declares the four `roundoff` rules of the
complex function `f` whose exact parts at the finite argument `a + i b` are the real expressions
`re` and `im`: `toReal_f_re`, `toReal_f_im`, `isFinite_f_re` and `isFinite_f_im`. `round` is the
theorem that `f` rounds its exact result once, as an equality or as `RoundsOnce`, and `parts`
gives the parts of that result. `where condition` adds a premise on `a` and `b`, the side of a
branch cut, which `round` and `parts` then take as their last argument.
-/
local syntax "function_rule " ident "(" ident ident ")" (" where " term)? " : "
    term ", " term " := " ident ", " ident : command

open Lean in
macro_rules
  | `(function_rule $f ($a $b) $[where $domain]? : $re, $im := $round, $parts) => do
  let z := mkIdent `z
  let reArgument ← `(Model.toReal ($z).re)
  let imArgument ← `(Model.toReal ($z).im)
  let substitute (term : Syntax) : MacroM Syntax := term.replaceM fun node =>
    if node.isIdent && node.getId == a.getId then pure (some reArgument)
    else if node.isIdent && node.getId == b.getId then pure (some imArgument)
    else pure none
  let re : Term := ⟨← substitute re⟩
  let im : Term := ⟨← substitute im⟩
  -- A function with a branch cut takes the side condition of its argument as one more premise.
  let (premises, proofs) ← match domain with
    | some condition => do
        let condition : Term := ⟨← substitute condition⟩
        pure (#[← `(Lean.Parser.Term.bracketedBinderF| (hdomain : $condition))],
          #[← `(hdomain)])
    | none => pure (#[], #[])
  let name (prefix_ suffix : String) : Ident :=
    mkIdent (Name.mkSimple s!"{prefix_}_{f.getId}_{suffix}")
  -- The docstring of a rule names the premise on the side of a branch cut when it has one.
  let scope : String := match domain with
    | some _ => "For an IEEE descriptor and a finite argument that meets the premise `hdomain` " ++
        "on the side of the branch cut"
    | none => "For an IEEE descriptor and a finite argument"
  let doc (text : String) : TSyntax ``Lean.Parser.Command.docComment :=
    FloatLib.Floats.ExecFloat.generatedDoc s!"{scope}, {text} "
  `($(doc ("a finite real part of this function is the real part of its exact result rounded " ++
      "once to nearest even.")):docComment
    @[roundoff_rule] theorem $(name "toReal" "re") {fmt : FloatFormat} ($z : ExecComplex fmt)
        (hfmt : fmt.isIEEE = true) (hre : Model.isFinite ($z).re = true)
        (him : Model.isFinite ($z).im = true) $premises*
        (hfinite : Model.isFinite ($f $z).re = true) :
        Model.toReal ($f $z).re = Model.roundAt fmt $re :=
      toReal_re_of_round hfmt
        (by first
          | exact RoundsOnce.of_eq ($round hfmt ((isFinite_eq_true_iff $z).2 ⟨hre, him⟩) $proofs*)
          | exact $round hfmt ((isFinite_eq_true_iff $z).2 ⟨hre, him⟩) $proofs*)
        ($parts ((isFinite_eq_true_iff $z).2 ⟨hre, him⟩) $proofs*) hfinite
    $(doc ("a finite imaginary part of this function is the imaginary part of its exact result " ++
      "rounded once to nearest even.")):docComment
    @[roundoff_rule] theorem $(name "toReal" "im") {fmt : FloatFormat} ($z : ExecComplex fmt)
        (hfmt : fmt.isIEEE = true) (hre : Model.isFinite ($z).re = true)
        (him : Model.isFinite ($z).im = true) $premises*
        (hfinite : Model.isFinite ($f $z).im = true) :
        Model.toReal ($f $z).im = Model.roundAt fmt $im :=
      toReal_im_of_round hfmt
        (by first
          | exact RoundsOnce.of_eq ($round hfmt ((isFinite_eq_true_iff $z).2 ⟨hre, him⟩) $proofs*)
          | exact $round hfmt ((isFinite_eq_true_iff $z).2 ⟨hre, him⟩) $proofs*)
        ($parts ((isFinite_eq_true_iff $z).2 ⟨hre, him⟩) $proofs*) hfinite
    $(doc ("the real part of this function is finite when the exact real part is at most the " ++
      "largest finite magnitude.")):docComment
    @[roundoff_rule] theorem $(name "isFinite" "re") {fmt : FloatFormat} ($z : ExecComplex fmt)
        (hfmt : fmt.isIEEE = true) (hre : Model.isFinite ($z).re = true)
        (him : Model.isFinite ($z).im = true) $premises*
        (hrange : |$re| ≤ Model.toReal (Model.posMaxFinite fmt)) :
        Model.isFinite ($f $z).re = true :=
      isFinite_re_of_round
        (by first
          | exact RoundsOnce.of_eq ($round hfmt ((isFinite_eq_true_iff $z).2 ⟨hre, him⟩) $proofs*)
          | exact $round hfmt ((isFinite_eq_true_iff $z).2 ⟨hre, him⟩) $proofs*)
        ($parts ((isFinite_eq_true_iff $z).2 ⟨hre, him⟩) $proofs*) hrange
    $(doc ("the imaginary part of this function is finite when the exact imaginary part is at " ++
      "most the largest finite magnitude.")):docComment
    @[roundoff_rule] theorem $(name "isFinite" "im") {fmt : FloatFormat} ($z : ExecComplex fmt)
        (hfmt : fmt.isIEEE = true) (hre : Model.isFinite ($z).re = true)
        (him : Model.isFinite ($z).im = true) $premises*
        (hrange : |$im| ≤ Model.toReal (Model.posMaxFinite fmt)) :
        Model.isFinite ($f $z).im = true :=
      isFinite_im_of_round
        (by first
          | exact RoundsOnce.of_eq ($round hfmt ((isFinite_eq_true_iff $z).2 ⟨hre, him⟩) $proofs*)
          | exact $round hfmt ((isFinite_eq_true_iff $z).2 ⟨hre, him⟩) $proofs*)
        ($parts ((isFinite_eq_true_iff $z).2 ⟨hre, him⟩) $proofs*) hrange)

/-! ## The rules -/

function_rule exp (a b) : Real.exp a * Real.cos b, Real.exp a * Real.sin b :=
  exp_eq, expExact_parts

function_rule sinh (a b) : Real.sinh a * Real.cos b, Real.cosh a * Real.sin b :=
  sinh_eq, sinhExact_parts

function_rule cosh (a b) : Real.cosh a * Real.cos b, Real.sinh a * Real.sin b :=
  cosh_eq, coshExact_parts

function_rule sin (a b) : Real.sin a * Real.cosh b, Real.cos a * Real.sinh b :=
  sin_eq, sinExact_parts

function_rule cos (a b) : Real.cos a * Real.cosh b, -(Real.sin a * Real.sinh b) :=
  cos_eq, cosExact_parts

function_rule tanh (a b) :
  Real.sinh (2 * a) / (Real.cosh (2 * a) + Real.cos (2 * b)),
  Real.sin (2 * b) / (Real.cosh (2 * a) + Real.cos (2 * b)) :=
  tanh_eq, tanhExact_parts

function_rule tan (a b) :
  Real.sin (2 * a) / (Real.cos (2 * a) + Real.cosh (2 * b)),
  Real.sinh (2 * b) / (Real.cos (2 * a) + Real.cosh (2 * b)) :=
  tan_eq, tanExact_parts

function_rule sigmoid (a b) :
  (1 + Real.sinh a / (Real.cosh a + Real.cos b)) / 2,
  Real.sin b / (Real.cosh a + Real.cos b) / 2 :=
  sigmoid_eq, sigmoidExact_parts

/-- `sqrt` rounds its exact result once at every finite argument. -/
private theorem sqrt_round (hfmt : fmt.isIEEE = true) (hz : isFinite z = true)
    (_ : 0 < Model.toReal z.re ∨ Model.toReal z.im ≠ 0) :
    sqrt z = (sqrtExact z).round fmt .nearest :=
  sqrt_eq hfmt hz

/-- `rsqrt` rounds its exact result once off the closed negative real axis. -/
private theorem rsqrt_round (hfmt : fmt.isIEEE = true) (hz : isFinite z = true)
    (hcut : 0 < Model.toReal z.re ∨ Model.toReal z.im ≠ 0) :
    rsqrt z = (rsqrtExact z).round fmt .nearest :=
  rsqrt_eq hfmt hz (ne_zero hcut)

/-- `log` rounds its exact result once off the closed negative real axis. -/
private theorem log_round (hfmt : fmt.isIEEE = true) (hz : isFinite z = true)
    (hcut : 0 < Model.toReal z.re ∨ Model.toReal z.im ≠ 0) :
    log z = (logExact z).round fmt .nearest :=
  log_eq hfmt hz (ne_zero hcut)

function_rule sqrt (a b) where 0 < a ∨ b ≠ 0 :
  √((√(a * a + b * b) + a) / 2), b / (2 * √((√(a * a + b * b) + a) / 2)) :=
  sqrt_round, sqrtExact_parts

function_rule rsqrt (a b) where 0 < a ∨ b ≠ 0 :
  √((√(a * a + b * b) + a) / 2) / √(a * a + b * b),
  -(b / (2 * √((√(a * a + b * b) + a) / 2)) / √(a * a + b * b)) :=
  rsqrt_round, rsqrtExact_parts

function_rule log (a b) where 0 < a ∨ b ≠ 0 :
  Real.log (a * a + b * b) / 2, Complex.arg ⟨a, b⟩ :=
  log_round, logExact_parts

/-- `expm1` rounds `exp z - 1` once at every finite argument: at a zero it returns the
argument. -/
private theorem expm1_round (hfmt : fmt.isIEEE = true) (hz : isFinite z = true) :
    RoundsOnce (expm1 z) (expm1Exact z) := by
  by_cases hzero : toComplex z = 0
  · rw [expm1_zero hz hzero]
    exact .of_zero hz hzero (by rw [expm1Exact_value hz, hzero, Complex.exp_zero, sub_self])
  · exact .of_eq (expm1_eq hfmt hz hzero)

function_rule expm1 (a b) : Real.exp a * Real.cos b - 1, Real.exp a * Real.sin b :=
  expm1_round, expm1Exact_parts

/-- `log1p` rounds `log (1 + z)` once at every finite argument with `1 + z` off the closed
negative real axis: at a zero it returns the argument. -/
private theorem log1p_round (hfmt : fmt.isIEEE = true) (hz : isFinite z = true)
    (hcut : 0 < 1 + Model.toReal z.re ∨ Model.toReal z.im ≠ 0) :
    RoundsOnce (log1p z) (log1pExact z) := by
  have harg : (1 + toComplex z).arg ≠ Real.pi := by
    rw [Ne, Complex.arg_eq_pi_iff]
    rintro ⟨hre, him⟩
    rcases hcut with h | h
    · exact absurd hre (not_lt.mpr (by simpa [toComplex] using h.le))
    · exact h (by simpa [toComplex] using him)
  by_cases hzero : toComplex z = 0
  · rw [log1p_zero hz hzero]
    exact .of_zero hz hzero (by
      rw [log1pExact_value hz (Or.inr harg), hzero, add_zero, Complex.log_one])
  · refine .of_eq (log1p_eq hfmt hz hzero fun hpole => ?_)
    have hre : 1 + Model.toReal z.re = 0 := by
      simpa [toComplex] using congrArg Complex.re hpole
    have him : Model.toReal z.im = 0 := by simpa [toComplex] using congrArg Complex.im hpole
    rcases hcut with h | h
    · exact absurd hre h.ne'
    · exact h him

function_rule log1p (a b) where 0 < 1 + a ∨ b ≠ 0 :
  Real.log ((1 + a) * (1 + a) + b * b) / 2, Complex.arg ⟨1 + a, b⟩ :=
  log1p_round, log1pExact_parts

/-! ## The power -/

/-- A certified power of finite arguments with the base off the closed negative real axis rounds
its exact result once. -/
private theorem pow_round {w : ExecComplex fmt} (hfmt : fmt.isIEEE = true)
    (hz : isFinite z = true) (hw : isFinite w = true)
    (hcut : 0 < Model.toReal z.re ∨ Model.toReal z.im ≠ 0)
    (hcertified : powCertified z w = true) :
    RoundsOnce (pow z w) (powExact z w) :=
  .of_eq (pow_eq hfmt hz hw (ne_zero hcut) .nearest (powLevels fmt) hcertified)

/--
`power_rules (x y c d) : re, im` declares the four `roundoff` rules of `pow z w` for a base
`x + i y` off the closed negative real axis and an exponent `c + i d`, with a certificate:
`toReal_pow_re`, `toReal_pow_im`, `isFinite_pow_re` and `isFinite_pow_im`. `re` and `im` are the
real expressions of the exact parts.
-/
local syntax "power_rules " "(" ident ident ident ident ")" " : " term ", " term : command

open Lean in
macro_rules
  | `(power_rules ($x $y $c $d) : $re, $im) => do
  let z := mkIdent `z
  let w := mkIdent `w
  let parts : Array (Name × Term) := #[(x.getId, ← `(Model.toReal ($z).re)),
    (y.getId, ← `(Model.toReal ($z).im)), (c.getId, ← `(Model.toReal ($w).re)),
    (d.getId, ← `(Model.toReal ($w).im))]
  let substitute (term : Syntax) : MacroM Syntax := term.replaceM fun node =>
    pure (if node.isIdent then (parts.find? (·.1 == node.getId)).map (·.2.raw) else none)
  let re : Term := ⟨← substitute re⟩
  let im : Term := ⟨← substitute im⟩
  let name (text : String) : Ident := mkIdent (Name.mkSimple text)
  `(/-- For an IEEE descriptor, finite arguments and a base off the closed negative real axis,
    a finite real part of a certified power is the real part of the exact power rounded once to
    nearest even. -/
    @[roundoff_rule] theorem $(name "toReal_pow_re") {fmt : FloatFormat}
        ($z $w : ExecComplex fmt) (hfmt : fmt.isIEEE = true)
        (hzre : Model.isFinite ($z).re = true) (hzim : Model.isFinite ($z).im = true)
        (hwre : Model.isFinite ($w).re = true) (hwim : Model.isFinite ($w).im = true)
        (hcut : 0 < Model.toReal ($z).re ∨ Model.toReal ($z).im ≠ 0)
        (hcertified : powCertified $z $w = true)
        (hfinite : Model.isFinite (pow $z $w).re = true) :
        Model.toReal (pow $z $w).re = Model.roundAt fmt $re :=
      toReal_re_of_round hfmt (pow_round hfmt ((isFinite_eq_true_iff $z).2 ⟨hzre, hzim⟩)
        ((isFinite_eq_true_iff $w).2 ⟨hwre, hwim⟩) hcut hcertified)
        (powExact_parts ((isFinite_eq_true_iff $z).2 ⟨hzre, hzim⟩)
          ((isFinite_eq_true_iff $w).2 ⟨hwre, hwim⟩) hcut) hfinite
    /-- For an IEEE descriptor, finite arguments and a base off the closed negative real axis,
    a finite imaginary part of a certified power is the imaginary part of the exact power
    rounded once to nearest even. -/
    @[roundoff_rule] theorem $(name "toReal_pow_im") {fmt : FloatFormat}
        ($z $w : ExecComplex fmt) (hfmt : fmt.isIEEE = true)
        (hzre : Model.isFinite ($z).re = true) (hzim : Model.isFinite ($z).im = true)
        (hwre : Model.isFinite ($w).re = true) (hwim : Model.isFinite ($w).im = true)
        (hcut : 0 < Model.toReal ($z).re ∨ Model.toReal ($z).im ≠ 0)
        (hcertified : powCertified $z $w = true)
        (hfinite : Model.isFinite (pow $z $w).im = true) :
        Model.toReal (pow $z $w).im = Model.roundAt fmt $im :=
      toReal_im_of_round hfmt (pow_round hfmt ((isFinite_eq_true_iff $z).2 ⟨hzre, hzim⟩)
        ((isFinite_eq_true_iff $w).2 ⟨hwre, hwim⟩) hcut hcertified)
        (powExact_parts ((isFinite_eq_true_iff $z).2 ⟨hzre, hzim⟩)
          ((isFinite_eq_true_iff $w).2 ⟨hwre, hwim⟩) hcut) hfinite
    /-- For an IEEE descriptor, finite arguments and a base off the closed negative real axis,
    the real part of a certified power is finite when the exact real part is at most the
    largest finite magnitude. -/
    @[roundoff_rule] theorem $(name "isFinite_pow_re") {fmt : FloatFormat}
        ($z $w : ExecComplex fmt) (hfmt : fmt.isIEEE = true)
        (hzre : Model.isFinite ($z).re = true) (hzim : Model.isFinite ($z).im = true)
        (hwre : Model.isFinite ($w).re = true) (hwim : Model.isFinite ($w).im = true)
        (hcut : 0 < Model.toReal ($z).re ∨ Model.toReal ($z).im ≠ 0)
        (hcertified : powCertified $z $w = true)
        (hrange : |$re| ≤ Model.toReal (Model.posMaxFinite fmt)) :
        Model.isFinite (pow $z $w).re = true :=
      isFinite_re_of_round (pow_round hfmt ((isFinite_eq_true_iff $z).2 ⟨hzre, hzim⟩)
        ((isFinite_eq_true_iff $w).2 ⟨hwre, hwim⟩) hcut hcertified)
        (powExact_parts ((isFinite_eq_true_iff $z).2 ⟨hzre, hzim⟩)
          ((isFinite_eq_true_iff $w).2 ⟨hwre, hwim⟩) hcut) hrange
    /-- For an IEEE descriptor, finite arguments and a base off the closed negative real axis,
    the imaginary part of a certified power is finite when the exact imaginary part is at most
    the largest finite magnitude. -/
    @[roundoff_rule] theorem $(name "isFinite_pow_im") {fmt : FloatFormat}
        ($z $w : ExecComplex fmt) (hfmt : fmt.isIEEE = true)
        (hzre : Model.isFinite ($z).re = true) (hzim : Model.isFinite ($z).im = true)
        (hwre : Model.isFinite ($w).re = true) (hwim : Model.isFinite ($w).im = true)
        (hcut : 0 < Model.toReal ($z).re ∨ Model.toReal ($z).im ≠ 0)
        (hcertified : powCertified $z $w = true)
        (hrange : |$im| ≤ Model.toReal (Model.posMaxFinite fmt)) :
        Model.isFinite (pow $z $w).im = true :=
      isFinite_im_of_round (pow_round hfmt ((isFinite_eq_true_iff $z).2 ⟨hzre, hzim⟩)
        ((isFinite_eq_true_iff $w).2 ⟨hwre, hwim⟩) hcut hcertified)
        (powExact_parts ((isFinite_eq_true_iff $z).2 ⟨hzre, hzim⟩)
          ((isFinite_eq_true_iff $w).2 ⟨hwre, hwim⟩) hcut) hrange)

power_rules (x y c d) :
  Real.exp (c * (Real.log (x * x + y * y) / 2) - d * Complex.arg ⟨x, y⟩) *
    Real.cos (d * (Real.log (x * x + y * y) / 2) + c * Complex.arg ⟨x, y⟩),
  Real.exp (c * (Real.log (x * x + y * y) / 2) - d * Complex.arg ⟨x, y⟩) *
    Real.sin (d * (Real.log (x * x + y * y) / 2) + c * Complex.arg ⟨x, y⟩)

end FloatLib.Floats.Formats.BinaryInterchange.ExecComplex
