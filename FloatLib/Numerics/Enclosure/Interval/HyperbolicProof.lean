/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Elementary.Slopes -- shake: keep (reexport moved declarations)
public import FloatLib.Numerics.Enclosure.Interval.ElementaryProof
public import FloatLib.Numerics.Enclosure.Interval.ExactProof
public import FloatLib.Numerics.Enclosure.Interval.Hyperbolic
public import FloatLib.Numerics.Enclosure.Interval.OperationsProof
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Containment for tangent and hyperbolic interval bounds

The tangent proof composes the sine, cosine, and division contracts. Hyperbolic sine is monotone,
and hyperbolic cosine is monotone on absolute values. Hyperbolic tangent uses the increasing map
`(u - 1) / (u + 1)` on nonnegative exponential values, which keeps its denominator strictly positive
even when a coarse exponential enclosure has lower endpoint zero. Each hyperbolic theorem is proved
once for every exponential enclosure that contains the exponential (`containsReal_sinhWith`,
`containsReal_coshWith`, `containsReal_tanhWith`), and the Taylor instances are corollaries.
-/

public section

namespace FloatLib.Numerics.Interval

/-- Successful tangent bounds contain the tangent of every real member of the input. -/
theorem containsReal_tanBounds? {I K : Interval ℚ} {terms : Nat}
    (h : tanBounds? I terms = some K) {x : ℝ} (hx : I.ContainsReal some x) :
    K.ContainsReal some (Real.tan x) := by
  rw [tanBounds?_def] at h
  rw [Real.tan_eq_sin_div_cos]
  exact containsReal_div? .exact h (containsReal_sinBounds I terms hx)
    (containsReal_cosBounds I terms hx)

/-- `sinhWith` contains the hyperbolic sine of every real member of the input, for every point
enclosure `exp` that contains the exponential at every rational. -/
theorem containsReal_sinhWith {exp : ℚ → Interval ℚ}
    (hexp : ∀ q : ℚ, (exp q).ContainsReal some (Real.exp q)) (I : Interval ℚ) {x : ℝ}
    (hx : I.ContainsReal some x) : (sinhWith exp I).ContainsReal some (Real.sinh x) := by
  rw [sinhWith_def]
  apply containsReal_monotoneBounds _ Real.sinh I
    (Real.sinh_strictMono.monotone.monotoneOn _) ?_ hx
  intro q _
  have hp := (containsReal_some_iff _ _).mp (hexp q)
  have hn := (containsReal_some_iff _ _).mp (hexp (-q))
  simp only [Rat.cast_neg] at hn
  apply (containsReal_some_iff _ _).mpr
  dsimp only
  push_cast
  rw [Real.sinh_eq]
  exact ⟨div_le_div_of_nonneg_right (sub_le_sub hp.1 hn.2) (by norm_num),
    div_le_div_of_nonneg_right (sub_le_sub hp.2 hn.1) (by norm_num)⟩

/-- Hyperbolic sine bounds contain the image of every real member of the input. -/
theorem containsReal_sinhBounds (I : Interval ℚ) (terms : Nat) {x : ℝ}
    (hx : I.ContainsReal some x) :
    (sinhBounds I terms).ContainsReal some (Real.sinh x) :=
  containsReal_sinhWith (fun q => (containsReal_some_iff _ _).2 (Enclosure.contains_exp q terms))
    I hx

/-- `coshWith` keeps the minimum at zero and contains the hyperbolic cosine of every real member of
the input, for every point enclosure `exp` that contains the exponential at every rational. -/
theorem containsReal_coshWith {exp : ℚ → Interval ℚ}
    (hexp : ∀ q : ℚ, (exp q).ContainsReal some (Real.exp q)) (I : Interval ℚ) {x : ℝ}
    (hx : I.ContainsReal some x) : (coshWith exp I).ContainsReal some (Real.cosh x) := by
  have ha : (absBounds I).ContainsReal some |x| := by
    rw [Exact.absBounds_eq]
    exact Exact.containsReal_abs hx
  have hnonneg : 0 ≤ (absBounds I).lo := by
    unfold absBounds
    split
    · assumption
    · split
      · exact neg_nonneg.mpr ‹I.hi ≤ 0›
      · exact le_rfl
  have hnonnegReal : (0 : ℝ) ≤ (absBounds I).lo := by exact_mod_cast hnonneg
  rw [← Real.cosh_abs x, coshWith_def]
  apply containsReal_monotoneBounds _ Real.cosh (absBounds I) ?_ ?_ ha
  · intro a ha b hb hab
    exact Real.cosh_strictMonoOn.monotoneOn
      (hnonnegReal.trans ha.1) (hnonnegReal.trans hb.1) hab
  · intro q _
    have hp := (containsReal_some_iff _ _).mp (hexp q)
    have hn := (containsReal_some_iff _ _).mp (hexp (-q))
    simp only [Rat.cast_neg] at hn
    apply (containsReal_some_iff _ _).mpr
    dsimp only
    push_cast
    refine ⟨max_le (Real.one_le_cosh _) ?_, ?_⟩
    · rw [Real.cosh_eq]
      exact div_le_div_of_nonneg_right (add_le_add hp.1 hn.1) (by norm_num)
    · rw [Real.cosh_eq]
      exact div_le_div_of_nonneg_right (add_le_add hp.2 hn.2) (by norm_num)

/-- Hyperbolic cosine bounds retain the minimum at zero and contain the whole real image. -/
theorem containsReal_coshBounds (I : Interval ℚ) (terms : Nat) {x : ℝ}
    (hx : I.ContainsReal some x) :
    (coshBounds I terms).ContainsReal some (Real.cosh x) :=
  containsReal_coshWith (fun q => (containsReal_some_iff _ _).2 (Enclosure.contains_exp q terms))
    I hx

private theorem tanh_eq_exp_twice (x : ℝ) :
    Real.tanh x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq, Real.exp_neg, two_mul, Real.exp_add]
  have hpos := Real.exp_pos x
  have hne := ne_of_gt hpos
  field_simp

private theorem tanh_ratio_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (a - 1) / (a + 1) ≤ (b - 1) / (b + 1) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  linarith

/-- `tanhWith` contains the hyperbolic tangent of every real member of the input, without a
denominator-domain failure, for every interval enclosure `exp` of the exponential. -/
theorem containsReal_tanhWith {exp : Interval ℚ → Interval ℚ}
    (hexp : ∀ (J : Interval ℚ) (y : ℝ), J.ContainsReal some y →
      (exp J).ContainsReal some (Real.exp y))
    (I : Interval ℚ) {x : ℝ} (hx : I.ContainsReal some x) :
    (tanhWith exp I).ContainsReal some (Real.tanh x) := by
  obtain ⟨hlo, hhi⟩ := (containsReal_some_iff I x).mp hx
  have htwice : (⟨2 * I.lo, 2 * I.hi⟩ : Interval ℚ).ContainsReal some (2 * x) := by
    apply (containsReal_some_iff _ _).mpr
    push_cast
    exact ⟨mul_le_mul_of_nonneg_left hlo (by norm_num),
      mul_le_mul_of_nonneg_left hhi (by norm_num)⟩
  have he := (containsReal_some_iff _ _).mp (hexp _ _ htwice)
  apply (containsReal_some_iff _ _).mpr
  rw [tanhWith_def]
  dsimp only
  push_cast
  rw [tanh_eq_exp_twice]
  exact ⟨tanh_ratio_mono (le_max_left _ _) (max_le (Real.exp_pos _).le he.1),
    tanh_ratio_mono (Real.exp_pos _).le (he.2.trans (le_max_right _ _))⟩

/-- Hyperbolic tangent bounds contain every real image without a denominator-domain failure. -/
theorem containsReal_tanhBounds (I : Interval ℚ) (terms : Nat) {x : ℝ}
    (hx : I.ContainsReal some x) :
    (tanhBounds I terms).ContainsReal some (Real.tanh x) :=
  containsReal_tanhWith (fun J _ hy => containsReal_expBounds J terms hy) I hx

end FloatLib.Numerics.Interval
