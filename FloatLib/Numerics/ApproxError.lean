/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Linarith

/-!
# Approximate results

Many operations do not promise the correctly rounded result. A hardware approximation, a libm
function documented "within 1 ulp", a faithful rounding, or a kernel that rounds an approximation
of the exact value all promise something weaker. `ApproxError` states such a promise in one form:
a result word `r` lies within `steps` steps of the correct rounding of some real `z` with
`|z - y| ≤ abs + rel * |y|`, where `y` is the exact result.

* "At most `k` ulps from the correct rounding" is `⟨k, 0, 0⟩` (so `z = y`);
* "absolute error at most `ε`" is `⟨0, ε, 0⟩`, and "relative error at most `ε`" is `⟨0, 0, ε⟩`:
  the result is the correct rounding of a real within the error.

The relation is general over formats. A format enters through two parameters: `rounds z c`, the
statement that word `c` is a correct rounding of `z`, and `within k r c`, the statement that the
words `r` and `c` are at most `k` steps apart. For binary formats `within` is
`Model.WithinSteps`, whose lemmas supply the hypotheses taken here. Special values (NaNs,
infinities, signed zeros) are left to the caller, who states them beside the relation.

`ApproxError.Holds.mono` weakens a bound in each of its three components, and
`ApproxError.Holds.abs_sub_le` and `ApproxError.Holds.abs_sub_le_of_round_rel` turn it into a
bound on the real value of the result.
-/

@[expose] public section

namespace FloatLib.Numerics

/-- A bound on an approximate result: within `steps` steps of the correct rounding of some value
within `abs + rel * |y|` of the exact result `y`. It serves any format and any source of
approximate results, such as hardware approximation instructions, library functions with stated
ulp bounds, and faithful rounding (`⟨1, 0, 0⟩`). -/
structure ApproxError where
  /-- The number of steps (ulps) allowed past the correct rounding. -/
  steps : ℕ
  /-- The absolute part of the allowed error before rounding. -/
  abs : ℝ
  /-- The relative part of the allowed error before rounding. -/
  rel : ℝ

namespace ApproxError

variable {W : Type*}

/-- Word `r` meets the bound `e` for the exact result `y`: some real `z` within
`e.abs + e.rel * |y|` of `y` correctly rounds (`rounds z c`) to a word `c` within `e.steps` steps
of `r` (`within e.steps r c`). The format is given by `rounds` and `within`, so the one relation
serves every format; special values are left to the caller. -/
def Holds (e : ApproxError) (rounds : ℝ → W → Prop) (within : ℕ → W → W → Prop) (y : ℝ)
    (r : W) : Prop :=
  ∃ z c, |z - y| ≤ e.abs + e.rel * |y| ∧ rounds z c ∧ within e.steps r c

variable {within : ℕ → W → W → Prop} {rounds : ℝ → W → Prop}
variable {e e' : ApproxError} {y : ℝ} {r : W}

/-- A bound holds for every larger step count, absolute part and relative part, when being within
`k` steps is monotone in `k` (`Model.WithinSteps.mono`). -/
theorem Holds.mono (hwithin : ∀ {j k : ℕ} {a b : W}, within j a b → j ≤ k → within k a b)
    (h : e.Holds rounds within y r) (hk : e.steps ≤ e'.steps)
    (ha : e.abs ≤ e'.abs) (hr : e.rel ≤ e'.rel) : e'.Holds rounds within y r := by
  obtain ⟨z, c, hz, hc, hd⟩ := h
  exact ⟨z, c, hz.trans (add_le_add ha (mul_le_mul_of_nonneg_right hr (abs_nonneg y))), hc,
    hwithin hd hk⟩

/-- A correct rounding of the exact result meets every bound with nonnegative parts, when every
word is within `k` steps of itself (`Model.WithinSteps.refl`). -/
theorem Holds.of_rounds (hrefl : ∀ a : W, within e.steps a a) (ha : 0 ≤ e.abs)
    (hr : 0 ≤ e.rel) (h : rounds y r) : e.Holds rounds within y r :=
  ⟨y, r, by rw [sub_self, abs_zero]; exact add_nonneg ha (mul_nonneg hr (abs_nonneg y)), h,
    hrefl r⟩

/-- A word within `j` steps of a word meeting a bound meets the bound with `j` more steps, when
the step relation composes: `j` steps followed by `e.steps` steps are `e.steps + j` steps. -/
theorem Holds.add_steps {r' : W} {j : ℕ}
    (htrans : ∀ c, within j r' r → within e.steps r c → within (e.steps + j) r' c)
    (h : e.Holds rounds within y r) (hj : within j r' r) :
    (⟨e.steps + j, e.abs, e.rel⟩ : ApproxError).Holds rounds within y r' := by
  obtain ⟨z, c, hz, hc, hd⟩ := h
  exact ⟨z, c, hz, hc, htrans c hj hd⟩

/-- The exact bound `⟨0, 0, 0⟩` holds exactly when the word is within no steps of a correct
rounding of the exact result. -/
theorem holds_zero_iff :
    (⟨0, 0, 0⟩ : ApproxError).Holds rounds within y r ↔ ∃ c, rounds y c ∧ within 0 r c := by
  constructor
  · rintro ⟨z, c, hz, hc, hd⟩
    have hz' : |z - y| ≤ 0 := by simpa using hz
    obtain rfl : z = y := sub_eq_zero.mp (abs_nonpos_iff.mp hz')
    exact ⟨c, hc, hd⟩
  · rintro ⟨c, hc, hrc⟩
    exact ⟨y, c, by simp, hc, hrc⟩

/-- A real-number error bound from `Holds`. If every correct rounding of a real within the bound
is within `u` of that real, and every word within `e.steps` steps of `r` has a value within `s` of
`r`'s value, then `r`'s value is within `s + u + e.abs + e.rel * |y|` of `y`. For an ulp bound,
`s` is `e.steps` times the largest ulp near `y` (`Model.WithinSteps.abs_toReal_sub_le`). -/
theorem Holds.abs_sub_le (val : W → ℝ) {u s : ℝ} (h : e.Holds rounds within y r)
    (hround : ∀ z c, rounds z c → |z - y| ≤ e.abs + e.rel * |y| → |val c - z| ≤ u)
    (hstep : ∀ c, within e.steps r c → |val r - val c| ≤ s) :
    |val r - y| ≤ s + u + (e.abs + e.rel * |y|) := by
  obtain ⟨z, c, hz, hc, hd⟩ := h
  have h1 := hstep c hd
  have h2 := hround z c hc hz
  have h3 := _root_.abs_sub_le (val r) (val c) y
  have h4 := _root_.abs_sub_le (val c) z y
  linarith

/-- A real-number error bound from `Holds` and a relative bound on the format's rounding: if every
correct rounding of a real `z` within the bound is within `η + ε * |z|` of `z`, then `r`'s value
is within `s + η + ε * ((1 + e.rel) * |y| + e.abs) + e.abs + e.rel * |y|` of `y`. With `η = 0`
and `ε` the unit roundoff this is the usual relative bound away from underflow and overflow. -/
theorem Holds.abs_sub_le_of_round_rel (val : W → ℝ) {η ε s : ℝ} (hε : 0 ≤ ε)
    (h : e.Holds rounds within y r)
    (hround : ∀ z c, rounds z c → |z - y| ≤ e.abs + e.rel * |y| → |val c - z| ≤ η + ε * |z|)
    (hstep : ∀ c, within e.steps r c → |val r - val c| ≤ s) :
    |val r - y| ≤ s + η + ε * ((1 + e.rel) * |y| + e.abs) + (e.abs + e.rel * |y|) := by
  have key := h.abs_sub_le val (u := η + ε * ((1 + e.rel) * |y| + e.abs)) ?_ hstep
  · linarith
  · intro z c hc hz
    have hzy : |z| ≤ (1 + e.rel) * |y| + e.abs := by
      have := abs_sub_abs_le_abs_sub z y
      linarith
    have := hround z c hc hz
    have := mul_le_mul_of_nonneg_left hzy hε
    linarith

end ApproxError

end FloatLib.Numerics
