/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Complex.Elementary.Sigmoid
public import FloatLib.Floats.Formats.BinaryInterchange.Complex.Elementary.ValueProof

/-!
# Correct rounding of the complex sigmoid function

For an IEEE descriptor and every finite argument, each part of `ExecComplex.sigmoid` is the
exact part of `1 / (1 + exp (-w))` rounded once in the requested direction (`sigmoid_eq`,
`sigmoidExact_value`). No premise restricts the argument: the poles `i (2k + 1) π` are not
rational.

The proof reads the function as `(1 + tanh (w / 2)) / 2` (`sigmoid_mk`): the parts of `tanh` at
half the argument are ordered by the comparators of `TanhComparison`, and an affine map of a real
that a comparator orders is ordered by `compareAffine` (`compareAffine_eq_real`).
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace ExecComplex

open FloatLib.Numerics

variable {fmt : FloatFormat}

/-! ## Affine maps of a part -/

/-- `compareAffine` orders `scale * t + shift` against every rational when `compare` orders
`t`. -/
theorem compareAffine_eq_real {scale shift : Rat} (hscale : scale ≠ 0)
    {compare : Rat → Ordering} {t : ℝ}
    (hcompare : ∀ boundary : Rat, compare boundary = cmp t (boundary : ℝ)) (boundary : Rat) :
    compareAffine scale shift compare boundary =
      cmp ((scale : ℝ) * t + shift) (boundary : ℝ) := by
  unfold compareAffine
  rw [hcompare]
  push_cast
  rcases lt_or_gt_of_ne hscale with hneg | hpos
  · have hreal : (scale : ℝ) < 0 := by exact_mod_cast hneg
    rw [ite_eq_right (not_lt.mpr hneg.le), cmp_swap]
    have hlt : ((boundary : ℝ) - shift) / scale < t ↔ (scale : ℝ) * t + shift < boundary := by
      rw [div_lt_iff_of_neg hreal]
      constructor <;> intro h <;> linarith
    have hgt : t < ((boundary : ℝ) - shift) / scale ↔ (boundary : ℝ) < scale * t + shift := by
      rw [lt_div_iff_of_neg hreal]
      constructor <;> intro h <;> linarith
    simp only [cmp, cmpUsing, hlt, hgt]
  · have hreal : (0 : ℝ) < scale := by exact_mod_cast hpos
    rw [ite_eq_left hpos]
    have hlt : t < ((boundary : ℝ) - shift) / scale ↔ (scale : ℝ) * t + shift < boundary := by
      rw [lt_div_iff₀ hreal]
      constructor <;> intro h <;> linarith
    have hgt : ((boundary : ℝ) - shift) / scale < t ↔ (boundary : ℝ) < scale * t + shift := by
      rw [div_lt_iff₀ hreal]
      constructor <;> intro h <;> linarith
    simp only [cmp, cmpUsing, hlt, hgt]

/-- A part whose comparator is an affine change of a comparator of `t` is an oracle for
`scale * t + shift`. -/
theorem Part.denotes_affine {scale shift : Rat} (hscale : scale ≠ 0)
    {compare : Rat → Ordering} {t : ℝ}
    (hcompare : ∀ boundary : Rat, compare boundary = cmp t (boundary : ℝ)) (zeroSign : Bool) :
    (Part.real (fmt := fmt) (compareAffine scale shift compare) zeroSign).Denotes
      ((scale : ℝ) * t + shift) zeroSign :=
  ⟨_, rfl, compareAffine_eq_real hscale hcompare⟩

/-- The affine image of an enclosure contains the affine image of the real. -/
theorem contains_affineBounds (scale shift : Rat) {interval : RationalInterval} {t : ℝ}
    (h : interval.Contains t) :
    (affineBounds scale shift interval).Contains ((scale : ℝ) * t + shift) :=
  RationalInterval.contains_add (RationalInterval.contains_scale h scale)
    (RationalInterval.contains_point shift)

/-- The affine image of an optional enclosure is sound when the enclosure is. -/
theorem contains_map_affineBounds (scale shift : Rat) {enclosure : Option RationalInterval}
    {t : ℝ} (h : ∀ interval, enclosure = some interval → interval.Contains t)
    (interval : RationalInterval)
    (hinterval : enclosure.map (affineBounds scale shift) = some interval) :
    interval.Contains ((scale : ℝ) * t + shift) := by
  obtain ⟨given, hgiven, rfl⟩ := Option.map_eq_some_iff.mp hinterval
  exact contains_affineBounds scale shift (h given hgiven)

/-! ## The sigmoid function in the parts of a hyperbolic tangent -/

/-- The complex hyperbolic cosine does not vanish where `cosh 2a + cos 2b` does not. -/
theorem cosh_mk_ne_zero {a b : ℝ} (hD : Real.cosh (2 * a) + Real.cos (2 * b) ≠ 0) :
    Complex.cosh ⟨a, b⟩ ≠ 0 := by
  intro hzero
  rw [cosh_mk] at hzero
  have hre : Real.cosh a * Real.cos b = 0 := congrArg Complex.re hzero
  have him : Real.sinh a * Real.sin b = 0 := congrArg Complex.im hzero
  have h1 := Real.cosh_sq a
  have h2 := Real.sin_sq_add_cos_sq b
  have hden : Real.cosh a * Real.cos b * (Real.cosh a * Real.cos b) +
      Real.sinh a * Real.sin b * (Real.sinh a * Real.sin b) =
      (Real.cosh (2 * a) + Real.cos (2 * b)) / 2 := by
    rw [Real.cosh_two_mul, Real.cos_two_mul]
    linear_combination (Real.cos b ^ 2 - 1 / 2) * h1 + Real.sinh a ^ 2 * h2
  rw [hre, him] at hden
  exact hD (by linarith)

/-- The sigmoid function is `(1 + tanh (w / 2)) / 2` where the hyperbolic cosine of `w / 2`
does not vanish. -/
theorem inv_one_add_exp_neg {w : ℂ} (hcosh : Complex.cosh w ≠ 0) :
    (1 + Complex.exp (-(2 * w)))⁻¹ = (1 + Complex.tanh w) / 2 := by
  have hinv : Complex.exp w * Complex.exp (-w) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hsum : 1 + Complex.exp (-(2 * w)) = 2 * Complex.cosh w * Complex.exp (-w) := by
    have hsquare : Complex.exp (-(2 * w)) = Complex.exp (-w) * Complex.exp (-w) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hsquare, Complex.cosh]
    linear_combination -hinv
  have hne : 2 * Complex.cosh w * Complex.exp (-w) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hcosh) (Complex.exp_ne_zero _)
  rw [hsum, inv_eq_one_div, eq_comm, eq_div_iff hne, Complex.tanh_eq_sinh_div_cosh]
  have hproduct : (1 + Complex.sinh w / Complex.cosh w) / 2 *
      (2 * Complex.cosh w * Complex.exp (-w)) =
      (Complex.cosh w + Complex.sinh w) * Complex.exp (-w) := by
    field_simp
  rw [hproduct, Complex.cosh_add_sinh, hinv]

/-- The parts of the sigmoid function, in the parts of the hyperbolic tangent of half the
argument, where `cosh x + cos y` does not vanish. -/
theorem sigmoid_mk (x y : ℝ) (hD : Real.cosh x + Real.cos y ≠ 0) :
    (1 + Complex.exp (-(⟨x, y⟩ : ℂ)))⁻¹ =
      ⟨(1 + TanhComparison.re (x / 2) (y / 2)) / 2, TanhComparison.im (x / 2) (y / 2) / 2⟩ := by
  have hx : 2 * (x / 2) = x := by ring
  have hy : 2 * (y / 2) = y := by ring
  have hD' : Real.cosh (2 * (x / 2)) + Real.cos (2 * (y / 2)) ≠ 0 := by rwa [hx, hy]
  have hdouble : (⟨x, y⟩ : ℂ) = 2 * ⟨x / 2, y / 2⟩ := by
    apply Complex.ext <;> simp [hx, hy]
  rw [hdouble, inv_one_add_exp_neg (cosh_mk_ne_zero hD'), tanh_mk _ _ hD']
  apply Complex.ext <;> simp

/-- The real part of the hyperbolic tangent is odd in the real part of the argument. -/
theorem TanhComparison.re_neg (a b : ℝ) : TanhComparison.re (-a) b = -TanhComparison.re a b := by
  simp only [TanhComparison.re, mul_neg, Real.sinh_neg, Real.cosh_neg, neg_div]

/-- The imaginary part of the hyperbolic tangent is even in the real part of the argument. -/
theorem TanhComparison.im_neg (a b : ℝ) : TanhComparison.im (-a) b = TanhComparison.im a b := by
  simp only [TanhComparison.im, mul_neg, Real.cosh_neg]

/-! ## The enclosures -/

/-- `(1 - t) / 2` for the real part `t` of a hyperbolic tangent, in `U = exp (-2a)` and
`C = cos b`. -/
private theorem half_one_sub_decay {U C : ℝ} (hD : (1 - U) * (1 - U) + 4 * U * (C * C) ≠ 0) :
    (-1 / 2 : ℝ) * ((1 - U) * (1 + U) / ((1 - U) * (1 - U) + 4 * U * (C * C))) + 1 / 2 =
      U * (U + (2 * (C * C) - 1)) / ((1 - U) * (1 - U) + 4 * U * (C * C)) := by
  generalize hdenominator : (1 - U) * (1 - U) + 4 * U * (C * C) = D at hD ⊢
  rw [eq_div_iff hD, add_mul, mul_assoc, div_mul_cancel₀ _ hD, ← hdenominator]
  ring

/-- On the imaginary axis the imaginary part of the hyperbolic tangent is the tangent. -/
private theorem half_tan_eq {β : ℝ} (hcos : Real.cos β ≠ 0) :
    (1 / 2 : ℝ) * Real.tan β = TanhComparison.im 0 β / 2 := by
  have hdenominator : 1 + Real.cos (2 * β) = 2 * Real.cos β ^ 2 := by
    rw [Real.cos_two_mul]
    ring
  have hne : 2 * Real.cos β ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hcos)
  have hquotient : 2 * Real.sin β * Real.cos β / (2 * Real.cos β ^ 2) =
      Real.sin β / Real.cos β := by
    rw [div_eq_div_iff hne hcos]
    ring
  simp only [TanhComparison.im, mul_zero, Real.cosh_zero]
  rw [hdenominator, Real.tan_eq_sin_div_cos, Real.sin_two_mul, hquotient]
  ring

/-- Every enclosure that `sigmoidDecay?` returns contains `(1 - t) / 2` for the real part `t`
of `tanh (a + i b)`, from an enclosure of `exp (-2a)`. -/
theorem contains_sigmoidDecay? {u : RationalInterval} {a b : Rat} {precision : Nat}
    {interval : RationalInterval} (hu : u.Contains (Real.exp (-(2 * (a : ℝ)))))
    (h : sigmoidDecay? u b precision = some interval) :
    interval.Contains (((-1 / 2 : Rat) : ℝ) * TanhComparison.re a b + ((1 / 2 : Rat) : ℝ)) := by
  unfold sigmoidDecay? at h
  obtain ⟨cosine, hcosine, h⟩ := Option.bind_eq_some_iff.mp h
  have hc : cosine.Contains (Real.cos (b : ℝ)) :=
    ProductComparison.contains_trigBounds? (trig := .cos) ⟨le_refl _, le_refl _⟩ hcosine
  dsimp only at h
  have hv := RationalInterval.contains_sub (RationalInterval.contains_point 1) hu
  have hden := RationalInterval.contains_add (RationalInterval.contains_mul hv hv)
    (RationalInterval.contains_mul (RationalInterval.contains_scale hu 4)
      (RationalInterval.contains_mul hc hc))
  have hnum := RationalInterval.contains_mul hu (RationalInterval.contains_add hu
    (RationalInterval.contains_sub
      (RationalInterval.contains_scale (RationalInterval.contains_mul hc hc) 2)
      (RationalInterval.contains_point 1)))
  split at h
  · rename_i hpos
    rw [← Option.some.inj h]
    have hvalue := RationalInterval.contains_divPositive hnum hden hpos
    have hD : (1 - Real.exp (-(2 * (a : ℝ)))) * (1 - Real.exp (-(2 * (a : ℝ)))) +
        4 * Real.exp (-(2 * (a : ℝ))) * (Real.cos (b : ℝ) * Real.cos (b : ℝ)) ≠ 0 := by
      have hreal := lt_of_lt_of_le ((Rat.cast_pos (K := ℝ)).mpr hpos) hden.1
      simp only [Rat.cast_one, Rat.cast_ofNat] at hreal
      exact hreal.ne'
    rw [TanhComparison.re_eq_decay, show ((-1 / 2 : Rat) : ℝ) = -1 / 2 by norm_num,
      show ((1 / 2 : Rat) : ℝ) = 1 / 2 by norm_num, half_one_sub_decay hD]
    simpa only [Rat.cast_one, Rat.cast_ofNat] using hvalue
  · simp at h

/-- Every enclosure that `sigmoidEnclosure?` returns contains the real part of the sigmoid
function, as the affine image of the real part of `tanh (a + i b)`. -/
theorem contains_sigmoidEnclosure? {negative : Bool} {a b : Rat}
    {interval : RationalInterval} (h : sigmoidEnclosure? fmt negative a b = some interval) :
    interval.Contains
      (((if negative then -1 / 2 else 1 / 2 : Rat) : ℝ) * TanhComparison.re a b +
        ((1 / 2 : Rat) : ℝ)) := by
  have hmapped (scale : Rat) (given : RationalInterval)
      (hgiven : (tanhEnclosure? fmt false a b).map (affineBounds scale (1 / 2)) = some given) :
      given.Contains ((scale : ℝ) * TanhComparison.re a b + ((1 / 2 : Rat) : ℝ)) :=
    contains_map_affineBounds scale (1 / 2)
      (fun _ henclosure => by simpa using contains_tanhEnclosure? henclosure) given hgiven
  unfold sigmoidEnclosure? at h
  cases negative with
  | false => exact hmapped (1 / 2) interval (by simpa using h)
  | true =>
      simp only [↓reduceIte] at h ⊢
      split at h
      · exact hmapped (-1 / 2) interval h
      · exact contains_of_refineTwice
          (fun precision _ henclosure =>
            contains_sigmoidDecay? (contains_decayBounds a precision) henclosure) interval h

/-! ## The exact result and the rounding -/

/-- The parts of `sigmoidRat` are the sigmoid function of the complex rational. -/
theorem sigmoidRat_denotes (x y : Rat) :
    (sigmoidRat fmt x y).Denotes
      ⟨(1 + Complex.exp (-(⟨(x : ℝ), (y : ℝ)⟩ : ℂ)))⁻¹, false, false⟩ := by
  have hD : Real.cosh (x : ℝ) + Real.cos (y : ℝ) ≠ 0 := by
    have h := cosh_add_cos_ratCast_ne_zero (x / 2) (y / 2)
    push_cast at h
    rwa [show 2 * ((x : ℝ) / 2) = x by ring, show 2 * ((y : ℝ) / 2) = y by ring] at h
  have hhalf : ((y / 2 : Rat) : ℝ) = (y : ℝ) / 2 := by push_cast; ring
  rw [sigmoid_mk _ _ hD]
  unfold sigmoidRat
  split
  · rename_i hx
    subst hx
    have hcos : Real.cos ((y / 2 : Rat) : ℝ) ≠ 0 := by
      by_cases hy : y / 2 = 0
      · simp [hy]
      · exact (Enclosure.irrational_cos_ratCast (y / 2) hy).ne_zero
    have htan : ((1 / 2 : Rat) : ℝ) * Real.tan ((y / 2 : Rat) : ℝ) + ((0 : Rat) : ℝ) =
        TanhComparison.im (((0 : Rat) : ℝ) / 2) ((y : ℝ) / 2) / 2 := by
      rw [Rat.cast_zero, zero_div, add_zero, ← hhalf, ← half_tan_eq hcos]
      norm_num
    refine ⟨?_, ?_⟩
    · have h := Part.ofRat_denotes (fmt := fmt) (1 / 2) false
      simpa [TanhComparison.re] using h
    · have hexact := Part.denotes_affine (fmt := fmt) (scale := 1 / 2) (shift := 0)
        (by norm_num) (TrigonometricComparison.prepareTan_eq_real (y / 2) (cacheLevels fmt)) false
      rw [htan] at hexact
      exact hexact.within fun interval hinterval => by
        rw [← htan]
        exact contains_map_affineBounds (1 / 2) 0
          (contains_orElse (fun _ hsmall => contains_smallTan? hsmall)
            (contains_of_refineTwice (fun _ _ henclosure => contains_tanBounds? henclosure)))
          interval hinterval
  · rename_i hx
    have hpos : 0 < |x| / 2 := by positivity
    have hcast : ((|x| / 2 : Rat) : ℝ) = |(x : ℝ)| / 2 := by push_cast; ring
    have hre : ((if x < 0 then -1 / 2 else 1 / 2 : Rat) : ℝ) *
        TanhComparison.re ((|x| / 2 : Rat) : ℝ) ((y / 2 : Rat) : ℝ) + ((1 / 2 : Rat) : ℝ) =
        (1 + TanhComparison.re ((x : ℝ) / 2) ((y : ℝ) / 2)) / 2 := by
      rw [hcast, hhalf]
      by_cases hneg : x < 0
      · have hreal : (x : ℝ) < 0 := by exact_mod_cast hneg
        rw [ite_eq_left hneg, abs_of_neg hreal, show -(x : ℝ) / 2 = -((x : ℝ) / 2) by ring,
          TanhComparison.re_neg]
        push_cast
        ring
      · have hreal : (0 : ℝ) ≤ x := by exact_mod_cast not_lt.mp hneg
        rw [ite_eq_right hneg, abs_of_nonneg hreal]
        push_cast
        ring
    have him : ((1 / 2 : Rat) : ℝ) *
        TanhComparison.im ((|x| / 2 : Rat) : ℝ) ((y / 2 : Rat) : ℝ) + ((0 : Rat) : ℝ) =
        TanhComparison.im ((x : ℝ) / 2) ((y : ℝ) / 2) / 2 := by
      rw [hcast, hhalf]
      by_cases hneg : (x : ℝ) < 0
      · rw [abs_of_neg hneg, show -(x : ℝ) / 2 = -((x : ℝ) / 2) by ring, TanhComparison.im_neg]
        push_cast
        ring
      · rw [abs_of_nonneg (not_lt.mp hneg)]
        push_cast
        ring
    refine ⟨?_, ?_⟩
    · have hexact := Part.denotes_affine (fmt := fmt)
        (scale := if x < 0 then -1 / 2 else 1 / 2) (shift := 1 / 2)
        (by split <;> norm_num)
        (TanhComparison.compareRe_eq_real (|x| / 2) (y / 2) (cacheLevels fmt) hpos) false
      rw [hre] at hexact
      exact hexact.within fun interval hinterval => by
        rw [← hre]
        have h := contains_sigmoidEnclosure? hinterval
        by_cases hneg : x < 0
        · simpa [hneg] using h
        · simpa [hneg] using h
    · have hexact := Part.denotes_affine (fmt := fmt) (scale := 1 / 2) (shift := 0)
        (by norm_num)
        (TanhComparison.compareIm_eq_real (|x| / 2) (y / 2) (cacheLevels fmt) hpos) false
      rw [him] at hexact
      exact hexact.within fun interval hinterval => by
        rw [← him]
        exact contains_map_affineBounds (1 / 2) 0
          (fun _ henclosure => by simpa using contains_tanhEnclosure? henclosure)
          interval hinterval

/--
The exact result of the sigmoid function at a finite argument: `1 / (1 + exp (-w))` where the
imaginary sign bit is clear, and its conjugate elsewhere, with positive zeros there.
-/
noncomputable def sigmoidExact : ExecComplex fmt → Exact :=
  Exact.ofUpperHalf fun z => ⟨(1 + Complex.exp (-toComplex z))⁻¹, false, false⟩

/-- At a finite argument the parts of `sigmoidCore` are the sigmoid function. -/
theorem sigmoidCore_denotes {z : ExecComplex fmt} (hz : isFinite z = true) :
    (sigmoidCore z).Denotes ⟨(1 + Complex.exp (-toComplex z))⁻¹, false, false⟩ := by
  obtain ⟨x, y, hx, hy, hw, -⟩ := exists_toRat?_of_isFinite hz
  simp only [sigmoidCore, hx, hy, hw]
  exact sigmoidRat_denotes x y

/--
For an IEEE descriptor, `sigmoid` of a finite argument is `1 / (1 + exp (-w))` with each part
rounded once in the direction `mode`.
-/
theorem sigmoid_eq (hfmt : fmt.isIEEE = true) {z : ExecComplex fmt} (hz : isFinite z = true)
    (mode : Model.IEEERoundingMode := .nearest) :
    sigmoid z mode = (sigmoidExact z).round fmt mode :=
  (Parts.ofUpperHalf_denotes hfmt (fun _ => True) (fun _ _ _ => trivial)
    (fun _ hζ _ _ => sigmoidCore_denotes hζ) hz trivial).round mode

/-- The exact result of `sigmoid` is `1 / (1 + exp (-w))` at every finite argument. -/
theorem sigmoidExact_value {z : ExecComplex fmt} (hz : isFinite z = true) :
    (sigmoidExact z).value = (1 + Complex.exp (-toComplex z))⁻¹ :=
  Exact.ofUpperHalf_value (f := fun w => (1 + Complex.exp (-w))⁻¹) (fun _ _ => rfl) hz
    (Or.inr (by rw [map_inv₀, map_add, map_one, ← Complex.exp_conj, map_neg]))

/-- The parts of the exact sigmoid function at a finite argument `a + i b`:
`(1 + sinh a / (cosh a + cos b)) / 2` and `sin b / (cosh a + cos b) / 2`. -/
theorem sigmoidExact_parts {z : ExecComplex fmt} (hz : isFinite z = true) :
    (sigmoidExact z).value =
      ⟨(1 + Real.sinh (Model.toReal z.re) /
          (Real.cosh (Model.toReal z.re) + Real.cos (Model.toReal z.im))) / 2,
        Real.sin (Model.toReal z.im) /
          (Real.cosh (Model.toReal z.re) + Real.cos (Model.toReal z.im)) / 2⟩ := by
  obtain ⟨x, y, hx, hy, -⟩ := exists_toRat?_of_isFinite hz
  have hD : Real.cosh (Model.toReal z.re) + Real.cos (Model.toReal z.im) ≠ 0 := by
    have h := cosh_add_cos_ratCast_ne_zero (x / 2) (y / 2)
    push_cast at h
    rwa [show 2 * ((x : ℝ) / 2) = x by ring, show 2 * ((y : ℝ) / 2) = y by ring,
      ← Model.Algebraic.toReal_of_toRat?_eq_some hx,
      ← Model.Algebraic.toReal_of_toRat?_eq_some hy] at h
  rw [sigmoidExact_value hz, toComplex, sigmoid_mk _ _ hD]
  simp only [TanhComparison.re, TanhComparison.im]
  rw [show 2 * (Model.toReal z.re / 2) = Model.toReal z.re by ring,
    show 2 * (Model.toReal z.im / 2) = Model.toReal z.im by ring]

/--
For an IEEE descriptor, `sigmoid (conj z) = conj (sigmoid z)` at every argument, a NaN or an
infinity included, in a rounding direction that `mode.negate` fixes.
-/
theorem sigmoid_conj (hfmt : fmt.isIEEE = true) (z : ExecComplex fmt)
    {mode : Model.IEEERoundingMode} (hmode : mode.negate = mode) :
    sigmoid (ExecComplex.conj z) mode = ExecComplex.conj (sigmoid z mode) :=
  Parts.round_ofUpperHalf_conj hfmt sigmoidCore z hmode

end ExecComplex
end FloatLib.Floats.Formats.BinaryInterchange
