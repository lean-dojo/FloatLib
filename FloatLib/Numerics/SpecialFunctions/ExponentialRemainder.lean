/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The remainder of the exponential series at a nonpositive argument

For `0 ≤ u` the series `∑ (-u) ^ k / k !` of `exp (-u)` alternates, and what its first `n` terms
leave out has the sign of the next term and is at most that term in magnitude.

* `exp_neg_sub_sum_bounds`:
  `0 ≤ (-1) ^ n (exp (-u) - ∑ k < n, (-u) ^ k / k !) ≤ u ^ n / n !`.
* `nonneg_and_le_of_hasDerivAt`: the comparison behind it. A function that vanishes at zero with
  a derivative between `0` and `c x ^ m` on `[0, ∞)` lies between `0` and
  `c x ^ (m + 1) / (m + 1)` there.

Integrated against a weight, this bounds the series of the error function and of the incomplete
gamma function by their first term left out.
-/

@[expose] public section

open Real Set

namespace FloatLib.Numerics

/-- A function that vanishes at zero and whose derivative on `[0, ∞)` lies between zero and
`c x ^ m` lies between zero and `c x ^ (m + 1) / (m + 1)` there. -/
theorem nonneg_and_le_of_hasDerivAt {f f' : ℝ → ℝ} {c : ℝ} {m : ℕ} (hzero : f 0 = 0)
    (hderiv : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x)
    (hbound : ∀ x, 0 ≤ x → 0 ≤ f' x ∧ f' x ≤ c * x ^ m) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x ∧ f x ≤ c * x ^ (m + 1) / (m + 1) := by
  have hcontinuous : ContinuousOn f (Ici 0) := fun y hy =>
    (hderiv y hy).continuousAt.continuousWithinAt
  have hinterior : interior (Ici (0 : ℝ)) = Ioi 0 := interior_Ici
  have hlower : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcontinuous ?_ ?_
    · rw [hinterior]
      exact fun y hy => (hderiv y (le_of_lt hy)).differentiableAt.differentiableWithinAt
    · rw [hinterior]
      intro y hy
      rw [(hderiv y (le_of_lt hy)).deriv]
      exact (hbound y (le_of_lt hy)).1
  have hpower : ∀ y : ℝ, HasDerivAt (fun y : ℝ => c * y ^ (m + 1) / (m + 1)) (c * y ^ m) y := by
    intro y
    have h := ((hasDerivAt_pow (m + 1) y).const_mul c).div_const ((m : ℝ) + 1)
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    convert h using 1
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
  have hupper : MonotoneOn (fun y => c * y ^ (m + 1) / (m + 1) - f y) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun y hy => (((hpower y).fun_sub (hderiv y hy)).continuousAt).continuousWithinAt
    · rw [hinterior]
      exact fun y hy =>
        ((hpower y).fun_sub (hderiv y (le_of_lt hy))).differentiableAt.differentiableWithinAt
    · rw [hinterior]
      intro y hy
      rw [((hpower y).fun_sub (hderiv y (le_of_lt hy))).deriv]
      linarith [(hbound y (le_of_lt hy)).2]
  constructor
  · have h := hlower (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
    rwa [hzero] at h
  · have h := hupper (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
    simp only [hzero] at h
    have hzero' : c * (0 : ℝ) ^ (m + 1) / (m + 1) - 0 = 0 := by simp
    rw [hzero'] at h
    linarith

/-- The derivative of the alternating exponential remainder is the previous remainder. -/
private theorem hasDerivAt_expRemainder (n : ℕ) (u : ℝ) :
    HasDerivAt (fun u : ℝ => (-1) ^ (n + 1) *
        (exp (-u) - ∑ k ∈ Finset.range (n + 1), (-u) ^ k / (k.factorial : ℝ)))
      ((-1) ^ n * (exp (-u) - ∑ k ∈ Finset.range n, (-u) ^ k / (k.factorial : ℝ))) u := by
  have hexp : HasDerivAt (fun u : ℝ => exp (-u)) (-exp (-u)) u := by
    simpa using (hasDerivAt_neg u).exp
  have hsum : HasDerivAt (fun u : ℝ => ∑ k ∈ Finset.range (n + 1), (-u) ^ k / (k.factorial : ℝ))
      (-∑ k ∈ Finset.range n, (-u) ^ k / (k.factorial : ℝ)) u := by
    have hterm : ∀ k ∈ Finset.range n,
        HasDerivAt (fun u : ℝ => (-u) ^ (k + 1) / ((k + 1).factorial : ℝ))
          (-((-u) ^ k / (k.factorial : ℝ))) u := by
      intro k _
      have h := ((hasDerivAt_neg u).pow (k + 1)).div_const (((k + 1).factorial : ℝ))
      convert h using 1
      rw [Nat.factorial_succ]
      push_cast
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hf : ((k.factorial : ℝ)) ≠ 0 := by positivity
      field_simp
    have h := HasDerivAt.sum hterm
    have hshift : (fun u : ℝ => ∑ k ∈ Finset.range (n + 1), (-u) ^ k / (k.factorial : ℝ)) =
        fun u : ℝ => (∑ k ∈ Finset.range n, (-u) ^ (k + 1) / ((k + 1).factorial : ℝ)) + 1 := by
      funext v
      rw [Finset.sum_range_succ']
      simp
    rw [hshift]
    have h' := h.add_const (1 : ℝ)
    simpa [Finset.sum_neg_distrib] using h'
  have h := (hexp.sub hsum).const_mul ((-1 : ℝ) ^ (n + 1))
  convert h using 1
  rw [pow_succ]
  ring

/-- The remainder of the exponential series at a nonpositive argument alternates in sign and is at
most the first term left out. -/
theorem exp_neg_sub_sum_bounds (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (-1) ^ n * (exp (-u) - ∑ k ∈ Finset.range n, (-u) ^ k / (k.factorial : ℝ)) ∧
      (-1) ^ n * (exp (-u) - ∑ k ∈ Finset.range n, (-u) ^ k / (k.factorial : ℝ)) ≤
        u ^ n / (n.factorial : ℝ) := by
  induction n generalizing u with
  | zero =>
      simp only [pow_zero, Finset.range_zero, Finset.sum_empty, sub_zero, one_mul,
        Nat.factorial_zero, Nat.cast_one, div_one]
      exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  | succ n ih =>
      have h := nonneg_and_le_of_hasDerivAt (c := 1 / (n.factorial : ℝ)) (m := n)
        (f := fun u : ℝ => (-1) ^ (n + 1) *
          (exp (-u) - ∑ k ∈ Finset.range (n + 1), (-u) ^ k / (k.factorial : ℝ)))
        (by
          simp only [neg_zero, Real.exp_zero]
          rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun k _ => by simp)]
          simp)
        (fun v _ => hasDerivAt_expRemainder n v)
        (fun v hv => ⟨(ih hv).1, by
          have := (ih hv).2
          rw [one_div, inv_mul_eq_div]
          exact this⟩) hu
      refine ⟨h.1, h.2.trans_eq ?_⟩
      rw [Nat.factorial_succ]
      push_cast
      field_simp

end FloatLib.Numerics
