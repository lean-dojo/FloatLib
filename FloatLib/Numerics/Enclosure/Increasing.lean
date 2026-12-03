/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Approximation
public import FloatLib.Numerics.Enclosure.Rational.Hull

/-!
# Enclosures of the inverse and of the image of a strictly increasing function

Take a real function `f` that strictly increases on `[lo, hi]` and has convergent rational
enclosures at every rational of that interval: an `Enclosure.Increasing lo hi` that encloses
`f`. Then every solution `x` of `f x = y` in `[lo, hi]`, for a rational `y`, has convergent
rational enclosures too, `Increasing.inverse`.

They come from a search on brackets. A step tests the two points a third and two thirds of the
way through the bracket against `y`, with enclosures of `f` there at growing indices, until one
of them is clear of `y`. That happens at some index, because `f` takes different values at the
two points, so at most one of the values is `y`. Plain bisection has no such argument: at a
midpoint whose value is exactly `y`, no enclosure is ever clear of it. The step keeps the part
of the bracket that the outcome leaves for `x`, which is at most two thirds of it.

Each step refines the enclosures of `f` at two points of the bracket until one of them is clear
of `y`. A guess saves the search: `Increasing.inverseNear` takes guesses of `x`, from a Newton
iteration for instance,
and returns the interval of radius `1 / 2 ^ (n + 1)` around the guess `n` when two enclosures of
`f` at its ends put `x` inside, and the enclosure of the search otherwise. The guesses need no
proof. `iterateLevels` produces them from an iteration that doubles the correct digits, level
by level.

The same structure gives the function at a real argument that is itself known by enclosures:
`Increasing.image s X` goes from the lower end of an enclosure of `f` at the lower end of `X n`
to the upper end of one at its upper end. So a function with enclosures at the rationals, such
as `exp` or `erf`, is evaluated at `x / √2`.

## Main statements

* `Increasing.inverse_spec`, `Increasing.inverseNear_spec`: enclosure `n` contains `x` and is at
  most `1 / 2 ^ n` wide.
* `Increasing.converges_inverse`, `Increasing.converges_inverseNear`: so the enclosures converge
  to `x`.
* `Increasing.converges_image`: for enclosures `X` that converge to a real `x` of `[lo, hi]` at
  which `f` is continuous within the interval, the enclosures `s.image X` converge to `f x`.
-/

@[expose] public section

namespace FloatLib.Numerics.Enclosure

open Filter RationalInterval Comparison
open scoped Topology

/-- Rational enclosures at the rationals of `[lo, hi]` that converge to the values of a real
function which strictly increases on `[lo, hi]`. The structure holds the enclosures. The
function is in a proof, so that evaluation does not need it. -/
structure Increasing (lo hi : ℚ) where
  /-- The enclosures at a rational `q`. -/
  intervals : ℚ → ℕ → RationalInterval
  /-- The interval has distinct ends. -/
  lt : lo < hi
  /-- They converge to the values of a function that strictly increases on the interval. -/
  exists_function : ∃ f : ℝ → ℝ, StrictMonoOn f (Set.Icc (lo : ℝ) (hi : ℝ)) ∧
    ∀ q : ℚ, lo ≤ q → q ≤ hi → Converges (intervals q) (f q)

/-- The enclosures of `s` are those of `f`: the function strictly increases on `[lo, hi]`, and
the enclosures at each rational of the interval converge to its value there. -/
def Increasing.Encloses {lo hi : ℚ} (s : Increasing lo hi) (f : ℝ → ℝ) : Prop :=
  StrictMonoOn f (Set.Icc (lo : ℝ) (hi : ℝ)) ∧
    ∀ q : ℚ, lo ≤ q → q ≤ hi → Converges (s.intervals q) (f q)

/-- A part of `[lo, hi]` with distinct ends. -/
structure Bracket (lo hi : ℚ) where
  /-- The left end. -/
  left : ℚ
  /-- The right end. -/
  right : ℚ
  /-- The left end is in the interval. -/
  le_left : lo ≤ left
  /-- The ends are distinct. -/
  lt : left < right
  /-- The right end is in the interval. -/
  right_le : right ≤ hi

namespace Bracket

variable {lo hi : ℚ}

/-- The point a third of the way through the bracket. -/
def third (b : Bracket lo hi) : ℚ :=
  (2 * b.left + b.right) / 3

/-- The point two thirds of the way through the bracket. -/
def twoThirds (b : Bracket lo hi) : ℚ :=
  (b.left + 2 * b.right) / 3

/-- The first test point is after the left end. -/
theorem left_lt_third (b : Bracket lo hi) : b.left < b.third := by
  rw [third]
  linarith [b.lt]

/-- The test points are distinct. -/
theorem third_lt_twoThirds (b : Bracket lo hi) : b.third < b.twoThirds := by
  rw [third, twoThirds]
  linarith [b.lt]

/-- The second test point is before the right end. -/
theorem twoThirds_lt_right (b : Bracket lo hi) : b.twoThirds < b.right := by
  rw [twoThirds]
  linarith [b.lt]

/-- The first test point of a bracket is in `[lo, hi]`. -/
theorem third_mem (b : Bracket lo hi) : lo ≤ b.third ∧ b.third ≤ hi :=
  ⟨b.le_left.trans b.left_lt_third.le,
    (b.third_lt_twoThirds.trans b.twoThirds_lt_right).le.trans b.right_le⟩

/-- The second test point of a bracket is in `[lo, hi]`. -/
theorem twoThirds_mem (b : Bracket lo hi) : lo ≤ b.twoThirds ∧ b.twoThirds ≤ hi :=
  ⟨b.le_left.trans (b.left_lt_third.trans b.third_lt_twoThirds).le,
    b.twoThirds_lt_right.le.trans b.right_le⟩

/-- The part of a bracket between two of its points. -/
def sub (b : Bracket lo hi) (left right : ℚ) (hleft : b.left ≤ left) (hlt : left < right)
    (hright : right ≤ b.right) : Bracket lo hi :=
  ⟨left, right, b.le_left.trans hleft, hlt, hright.trans b.right_le⟩

/--
The part of the bracket that enclosures `first` and `second` of `f` at its two test points leave
for a solution of `f x = y`: an enclosure below `y` puts the solution after its point, and one
above `y` puts it before.
-/
def cut (b : Bracket lo hi) (y : ℚ) (first second : RationalInterval) : Bracket lo hi :=
  if second.hi < y then
    b.sub b.twoThirds b.right (b.left_lt_third.trans b.third_lt_twoThirds).le
      b.twoThirds_lt_right le_rfl
  else if y < first.lo then
    b.sub b.left b.third le_rfl b.left_lt_third
      (b.third_lt_twoThirds.trans b.twoThirds_lt_right).le
  else if first.hi < y then
    if y < second.lo then
      b.sub b.third b.twoThirds b.left_lt_third.le b.third_lt_twoThirds
        b.twoThirds_lt_right.le
    else
      b.sub b.third b.right b.left_lt_third.le
        (b.third_lt_twoThirds.trans b.twoThirds_lt_right) le_rfl
  else if y < second.lo then
    b.sub b.left b.twoThirds le_rfl (b.left_lt_third.trans b.third_lt_twoThirds)
      b.twoThirds_lt_right.le
  else b

/-- When one of the two enclosures is clear of `y`, the cut is at most two thirds of the
bracket. -/
theorem cut_width_le (b : Bracket lo hi) {y : ℚ} {first second : RationalInterval}
    (h : Separates first y ∨ Separates second y) :
    (b.cut y first second).right - (b.cut y first second).left ≤
      2 / 3 * (b.right - b.left) := by
  have hwidth := b.lt
  unfold cut
  split_ifs with h1 h2 h3 h4 h5
  · simp only [sub, twoThirds]
    linarith
  · simp only [sub, third]
    linarith
  · simp only [sub, third, twoThirds]
    linarith
  · simp only [sub, third]
    linarith
  · simp only [sub, twoThirds]
    linarith
  · rcases h with h | h
    · rcases h with h | h
      · exact absurd h h3
      · exact absurd h h2
    · rcases h with h | h
      · exact absurd h h1
      · exact absurd h h5

/-- The cut keeps a point of the bracket that every enclosure below `y` puts after its test
point and every enclosure above `y` puts before. -/
theorem mem_cut (b : Bracket lo hi) {y : ℚ} {first second : RationalInterval} {x : ℝ}
    (hx : (b.left : ℝ) ≤ x ∧ x ≤ (b.right : ℝ))
    (hfirstBelow : first.hi < y → (b.third : ℝ) ≤ x)
    (hfirstAbove : y < first.lo → x ≤ (b.third : ℝ))
    (hsecondBelow : second.hi < y → (b.twoThirds : ℝ) ≤ x)
    (hsecondAbove : y < second.lo → x ≤ (b.twoThirds : ℝ)) :
    ((b.cut y first second).left : ℝ) ≤ x ∧ x ≤ ((b.cut y first second).right : ℝ) := by
  unfold cut
  split_ifs with h1 h2 h3 h4 h5
  · exact ⟨hsecondBelow h1, hx.2⟩
  · exact ⟨hx.1, hfirstAbove h2⟩
  · exact ⟨hfirstBelow h3, hsecondAbove h4⟩
  · exact ⟨hfirstBelow h3, hx.2⟩
  · exact ⟨hx.1, hsecondAbove h5⟩
  · exact hx

end Bracket

namespace Increasing

variable {lo hi : ℚ}

/-- The indices `start + 2 ^ level - 1` tend to infinity with the level. -/
private theorem tendsto_probe (start : ℕ) :
    Tendsto (fun level : ℕ => start + (2 ^ level - 1)) atTop atTop := by
  refine tendsto_atTop_mono (fun level => ?_) tendsto_id
  have h : level < 2 ^ level := Nat.lt_two_pow_self
  change level ≤ start + (2 ^ level - 1)
  omega

/-- A rational of `[lo, hi]` is in the real interval. -/
private theorem mem_Icc {q : ℚ} (h : lo ≤ q ∧ q ≤ hi) : (q : ℝ) ∈ Set.Icc (lo : ℝ) (hi : ℝ) :=
  ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

/--
At one of the two test points of a bracket, an enclosure at some index `start + 2 ^ level - 1`
is clear of `y`: the function takes different values at the two points.
-/
theorem exists_separates (s : Increasing lo hi) (y : ℚ) (b : Bracket lo hi) (start : ℕ) :
    ∃ level, Separates (s.intervals b.third (start + (2 ^ level - 1))) y ∨
      Separates (s.intervals b.twoThirds (start + (2 ^ level - 1))) y := by
  obtain ⟨f, hmono, hconverges⟩ := s.exists_function
  have hlt : f b.third < f b.twoThirds :=
    hmono (mem_Icc b.third_mem) (mem_Icc b.twoThirds_mem)
      (by exact_mod_cast b.third_lt_twoThirds)
  by_cases hfirst : f b.third = (y : ℝ)
  · have hne : f b.twoThirds ≠ (y : ℝ) := fun h => by
      rw [hfirst, h] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨level, hlevel⟩ := ((hconverges _ b.twoThirds_mem.1 b.twoThirds_mem.2).comp
      (tendsto_probe start)).exists_separates hne
    exact ⟨level, Or.inr hlevel⟩
  · obtain ⟨level, hlevel⟩ := ((hconverges _ b.third_mem.1 b.third_mem.2).comp
      (tendsto_probe start)).exists_separates hfirst
    exact ⟨level, Or.inl hlevel⟩

/-- The first index at which a step tests the points of a bracket: the number of binary digits
of the reciprocal of its width, plus `excess`. -/
def start (b : Bracket lo hi) (excess : ℕ) : ℕ :=
  Nat.log2 ((b.right - b.left).den / (b.right - b.left).num.natAbs) + excess

/-- The level at which a step from a bracket has an enclosure clear of `y`. -/
def level (s : Increasing lo hi) (y : ℚ) (b : Bracket lo hi) (excess : ℕ) : ℕ :=
  findLeast (fun level => Separates (s.intervals b.third (start b excess + (2 ^ level - 1))) y ∨
    Separates (s.intervals b.twoThirds (start b excess + (2 ^ level - 1))) y)
    (exists_separates s y b (start b excess))

/--
One step of the search for a solution of `f x = y`: the cut of the bracket by the first
enclosures of `f` at its two test points of which one is clear of `y`, and the excess of their
index, with which the next step starts.
-/
def step (s : Increasing lo hi) (y : ℚ) (b : Bracket lo hi) (excess : ℕ) :
    Bracket lo hi × ℕ :=
  let index := start b excess + (2 ^ level s y b excess - 1)
  (b.cut y (s.intervals b.third index) (s.intervals b.twoThirds index),
    excess + (2 ^ level s y b excess - 1))

/-- A step leaves at most two thirds of the bracket. -/
theorem step_width_le (s : Increasing lo hi) (y : ℚ) (b : Bracket lo hi) (excess : ℕ) :
    (step s y b excess).1.right - (step s y b excess).1.left ≤ 2 / 3 * (b.right - b.left) := by
  have h := Nat.find_spec (exists_separates s y b (start b excess))
  rw [← findLeast_eq_find] at h
  exact b.cut_width_le h

/-- A solution of `f x = y` in `[lo, hi]` is at or after a rational of the interval with an
enclosure below `y`. -/
theorem le_of_hi_lt (s : Increasing lo hi) {f : ℝ → ℝ} (hf : s.Encloses f) {y : ℚ} {x : ℝ}
    (hx : x ∈ Set.Icc (lo : ℝ) (hi : ℝ)) (hfx : f x = y) {q : ℚ} (hq : lo ≤ q ∧ q ≤ hi)
    {n : ℕ} (h : (s.intervals q n).hi < y) : (q : ℝ) ≤ x := by
  by_contra hnot
  have hvalue := hf.1 hx (mem_Icc hq) (not_le.mp hnot)
  have hcontains := ((hf.2 q hq.1 hq.2).contains n).2
  have hreal : ((s.intervals q n).hi : ℝ) < (y : ℝ) := by exact_mod_cast h
  linarith

/-- A solution of `f x = y` in `[lo, hi]` is at or before a rational of the interval with an
enclosure above `y`. -/
theorem le_of_lt_lo (s : Increasing lo hi) {f : ℝ → ℝ} (hf : s.Encloses f) {y : ℚ} {x : ℝ}
    (hx : x ∈ Set.Icc (lo : ℝ) (hi : ℝ)) (hfx : f x = y) {q : ℚ} (hq : lo ≤ q ∧ q ≤ hi)
    {n : ℕ} (h : y < (s.intervals q n).lo) : x ≤ (q : ℝ) := by
  by_contra hnot
  have hvalue := hf.1 (mem_Icc hq) hx (not_le.mp hnot)
  have hcontains := ((hf.2 q hq.1 hq.2).contains n).1
  have hreal : (y : ℝ) < ((s.intervals q n).lo : ℝ) := by exact_mod_cast h
  linarith

/-- A step keeps every solution of `f x = y` that the bracket holds. -/
theorem mem_step (s : Increasing lo hi) {f : ℝ → ℝ} (hf : s.Encloses f) {y : ℚ} {x : ℝ}
    (hx : x ∈ Set.Icc (lo : ℝ) (hi : ℝ)) (hfx : f x = y) (b : Bracket lo hi) (excess : ℕ)
    (hb : (b.left : ℝ) ≤ x ∧ x ≤ (b.right : ℝ)) :
    ((step s y b excess).1.left : ℝ) ≤ x ∧ x ≤ ((step s y b excess).1.right : ℝ) :=
  b.mem_cut hb (le_of_hi_lt s hf hx hfx b.third_mem) (le_of_lt_lo s hf hx hfx b.third_mem)
    (le_of_hi_lt s hf hx hfx b.twoThirds_mem) (le_of_lt_lo s hf hx hfx b.twoThirds_mem)

/-- Steps from a bracket until it is at most `width` wide, and at most `fuel` of them. -/
def refine (s : Increasing lo hi) (y width : ℚ) : ℕ → Bracket lo hi → ℕ → Bracket lo hi
  | 0, b, _ => b
  | fuel + 1, b, excess =>
      if b.right - b.left ≤ width then b
      else
        match step s y b excess with
        | (next, excess) => refine s y width fuel next excess

/-- After the steps the bracket is at most `width` wide, or at most `(2 / 3) ^ fuel` of what it
was. -/
theorem refine_width_le (s : Increasing lo hi) (y width : ℚ) (fuel : ℕ) (b : Bracket lo hi)
    (excess : ℕ) :
    (refine s y width fuel b excess).right - (refine s y width fuel b excess).left ≤
      max width ((2 / 3) ^ fuel * (b.right - b.left)) := by
  induction fuel generalizing b excess with
  | zero =>
      refine le_max_of_le_right ?_
      simp [refine]
  | succ fuel ih =>
      rw [refine]
      split_ifs with hwidth
      · exact le_max_of_le_left hwidth
      · refine (ih (step s y b excess).1 (step s y b excess).2).trans
          (max_le_max le_rfl ?_)
        have hstep := step_width_le s y b excess
        have hpower : (0 : ℚ) ≤ (2 / 3) ^ fuel := by positivity
        calc (2 / 3 : ℚ) ^ fuel *
              ((step s y b excess).1.right - (step s y b excess).1.left)
            ≤ (2 / 3) ^ fuel * (2 / 3 * (b.right - b.left)) :=
              mul_le_mul_of_nonneg_left hstep hpower
          _ = (2 / 3) ^ (fuel + 1) * (b.right - b.left) := by ring

/-- The steps keep every solution of `f x = y` that the bracket holds. -/
theorem mem_refine (s : Increasing lo hi) {f : ℝ → ℝ} (hf : s.Encloses f) {y : ℚ} {x : ℝ}
    (hx : x ∈ Set.Icc (lo : ℝ) (hi : ℝ)) (hfx : f x = y) (width : ℚ) (fuel : ℕ)
    (b : Bracket lo hi) (excess : ℕ) (hb : (b.left : ℝ) ≤ x ∧ x ≤ (b.right : ℝ)) :
    ((refine s y width fuel b excess).left : ℝ) ≤ x ∧
      x ≤ ((refine s y width fuel b excess).right : ℝ) := by
  induction fuel generalizing b excess with
  | zero => exact hb
  | succ fuel ih =>
      rw [refine]
      split_ifs with hwidth
      · exact hb
      · exact ih (step s y b excess).1 (step s y b excess).2
          (mem_step s hf hx hfx b excess hb)

/-- The number of steps that brings `[lo, hi]` to a width of `1 / 2 ^ n` when each one leaves
two thirds. -/
def fuel (lo hi : ℚ) (n : ℕ) : ℕ :=
  2 * (n + (Nat.log2 ⌈hi - lo⌉.toNat + 1))

/--
Enclosure `n` of the solution `x` of `f x = y` in `[lo, hi]`: the bracket that the search
reaches from `[lo, hi]` when it stops at a width of `1 / 2 ^ n`.
-/
def inverse (s : Increasing lo hi) (y : ℚ) (n : ℕ) : RationalInterval :=
  let b := refine s y (1 / 2 ^ n) (fuel lo hi n) ⟨lo, hi, le_rfl, s.lt, le_rfl⟩ 4
  ⟨b.left, b.right⟩

/--
**The enclosures of the inverse.** For a function `f` that `s` encloses and a solution `x` of
`f x = y` in `[lo, hi]`, enclosure `n` contains `x` and is at most `1 / 2 ^ n` wide.
-/
theorem inverse_spec (s : Increasing lo hi) {f : ℝ → ℝ} (hf : s.Encloses f) {y : ℚ} {x : ℝ}
    (hx : x ∈ Set.Icc (lo : ℝ) (hi : ℝ)) (hfx : f x = y) (n : ℕ) :
    (s.inverse y n).Contains x ∧
      ((s.inverse y n).hi : ℝ) - ((s.inverse y n).lo : ℝ) ≤ 1 / 2 ^ n := by
  refine ⟨mem_refine s hf hx hfx _ _ _ _ hx, ?_⟩
  have hwidth := refine_width_le s y (1 / 2 ^ n) (fuel lo hi n) ⟨lo, hi, le_rfl, s.lt, le_rfl⟩ 4
  have hfuel : (2 / 3 : ℚ) ^ fuel lo hi n * (hi - lo) ≤ 1 / 2 ^ n := by
    have hceil : hi - lo ≤ (⌈hi - lo⌉.toNat : ℚ) := by
      refine (Int.le_ceil (hi - lo)).trans ?_
      exact_mod_cast Int.self_le_toNat ⌈hi - lo⌉
    have hlog : (⌈hi - lo⌉.toNat : ℚ) < 2 ^ (Nat.log2 ⌈hi - lo⌉.toNat + 1) := by
      exact_mod_cast Nat.lt_log2_self (n := ⌈hi - lo⌉.toNat)
    have hpositive : (0 : ℚ) < hi - lo := sub_pos.mpr s.lt
    have hstep : (2 / 3 : ℚ) ^ 2 ≤ 1 / 2 := by norm_num
    have hpower : ((2 / 3 : ℚ) ^ 2) ^ (n + (Nat.log2 ⌈hi - lo⌉.toNat + 1)) ≤
        (1 / 2) ^ (n + (Nat.log2 ⌈hi - lo⌉.toNat + 1)) :=
      pow_le_pow_left₀ (by positivity) hstep _
    rw [fuel, pow_mul]
    calc ((2 / 3 : ℚ) ^ 2) ^ (n + (Nat.log2 ⌈hi - lo⌉.toNat + 1)) * (hi - lo)
        ≤ (1 / 2) ^ (n + (Nat.log2 ⌈hi - lo⌉.toNat + 1)) *
            2 ^ (Nat.log2 ⌈hi - lo⌉.toNat + 1) :=
          mul_le_mul hpower (hceil.trans hlog.le) hpositive.le (by positivity)
      _ = 1 / 2 ^ n := by
          rw [pow_add, one_div_pow, one_div_pow]
          field_simp
  have hrational : (s.inverse y n).hi - (s.inverse y n).lo ≤ 1 / 2 ^ n :=
    hwidth.trans (max_le le_rfl hfuel)
  have hreal : (((s.inverse y n).hi - (s.inverse y n).lo : ℚ) : ℝ) ≤ ((1 / 2 ^ n : ℚ) : ℝ) :=
    Rat.cast_le (K := ℝ).mpr hrational
  push_cast at hreal
  exact hreal

/--
**The inverse of a strictly increasing function has convergent enclosures.** For a function `f`
that strictly increases on `[lo, hi]`, with the convergent enclosures `s` at the rationals of
the interval, and a solution `x` of `f x = y` in `[lo, hi]` for a rational `y`, the enclosures
`s.inverse y` converge to `x`.
-/
theorem converges_inverse (s : Increasing lo hi) {f : ℝ → ℝ} (hf : s.Encloses f) {y : ℚ}
    {x : ℝ} (hx : x ∈ Set.Icc (lo : ℝ) (hi : ℝ)) (hfx : f x = y) :
    Converges (s.inverse y) x :=
  converges_of_width_le 1 (inverse_spec s hf hx hfx)

/--
Enclosure `n` of the solution of `f x = y` from guesses. When enclosures of `f` at the two
points `1 / 2 ^ (n + 1)` from `guess n`, cut to `[lo, hi]`, at the index `index n`, put the
solution between them, it is the interval between them. Otherwise it is the enclosure
`s.inverse y n` of the search. The guesses come without proof, and good ones save the search.
-/
def inverseNear (s : Increasing lo hi) (y : ℚ) (guess : ℕ → ℚ) (index : ℕ → ℕ) (n : ℕ) :
    RationalInterval :=
  if max lo (guess n - 1 / 2 ^ (n + 1)) ≤ min hi (guess n + 1 / 2 ^ (n + 1)) ∧
      (max lo (guess n - 1 / 2 ^ (n + 1)) = lo ∨
        (s.intervals (max lo (guess n - 1 / 2 ^ (n + 1))) (index n)).hi < y) ∧
      (min hi (guess n + 1 / 2 ^ (n + 1)) = hi ∨
        y < (s.intervals (min hi (guess n + 1 / 2 ^ (n + 1))) (index n)).lo) then
    ⟨max lo (guess n - 1 / 2 ^ (n + 1)), min hi (guess n + 1 / 2 ^ (n + 1))⟩
  else s.inverse y n

/--
**The enclosures from guesses.** For a function `f` that `s` encloses and a solution `x` of
`f x = y` in `[lo, hi]`, enclosure `n` contains `x` and is at most `1 / 2 ^ n` wide, whatever the
guesses and the indices are.
-/
theorem inverseNear_spec (s : Increasing lo hi) {f : ℝ → ℝ} (hf : s.Encloses f) {y : ℚ}
    {x : ℝ} (hx : x ∈ Set.Icc (lo : ℝ) (hi : ℝ)) (hfx : f x = y) (guess : ℕ → ℚ)
    (index : ℕ → ℕ) (n : ℕ) :
    (s.inverseNear y guess index n).Contains x ∧
      ((s.inverseNear y guess index n).hi : ℝ) - ((s.inverseNear y guess index n).lo : ℝ) ≤
        1 / 2 ^ n := by
  unfold inverseNear
  split_ifs with h
  · obtain ⟨hle, hleft, hright⟩ := h
    have hlo : lo ≤ max lo (guess n - 1 / 2 ^ (n + 1)) := le_max_left _ _
    have hhi : min hi (guess n + 1 / 2 ^ (n + 1)) ≤ hi := min_le_left _ _
    have hcontains : ((max lo (guess n - 1 / 2 ^ (n + 1)) : ℚ) : ℝ) ≤ x ∧
        x ≤ ((min hi (guess n + 1 / 2 ^ (n + 1)) : ℚ) : ℝ) := by
      constructor
      · rcases hleft with heq | hlt
        · rw [heq]
          exact hx.1
        · exact le_of_hi_lt s hf hx hfx ⟨hlo, hle.trans hhi⟩ hlt
      · rcases hright with heq | hlt
        · rw [heq]
          exact hx.2
        · exact le_of_lt_lo s hf hx hfx ⟨hlo.trans hle, hhi⟩ hlt
    refine ⟨hcontains, ?_⟩
    have hradius : (1 : ℚ) / 2 ^ (n + 1) + 1 / 2 ^ (n + 1) = 1 / 2 ^ n := by
      rw [pow_succ]
      field_simp
      ring
    have hwidth : min hi (guess n + 1 / 2 ^ (n + 1)) - max lo (guess n - 1 / 2 ^ (n + 1)) ≤
        1 / 2 ^ n := by
      linarith [le_max_right lo (guess n - 1 / 2 ^ (n + 1)),
        min_le_right hi (guess n + 1 / 2 ^ (n + 1))]
    have hreal := Rat.cast_le (K := ℝ).mpr hwidth
    rw [Rat.cast_sub] at hreal
    refine hreal.trans_eq ?_
    push_cast
    rfl
  · exact inverse_spec s hf hx hfx n

/--
**The enclosures from guesses converge.** For a function `f` that strictly increases on
`[lo, hi]`, with the convergent enclosures `s`, and a solution `x` of `f x = y` in `[lo, hi]`
for a rational `y`, the enclosures `s.inverseNear y guess index` converge to `x`, whatever the
guesses and the indices are.
-/
theorem converges_inverseNear (s : Increasing lo hi) {f : ℝ → ℝ} (hf : s.Encloses f) {y : ℚ}
    {x : ℝ} (hx : x ∈ Set.Icc (lo : ℝ) (hi : ℝ)) (hfx : f x = y) (guess : ℕ → ℚ)
    (index : ℕ → ℕ) : Converges (s.inverseNear y guess index) x :=
  converges_of_width_le 1 (inverseNear_spec s hf hx hfx guess index)

/-! ## Guesses -/

end Increasing

/-- Steps of an iteration from `x` until one moves the value by at most `tolerance`, and at most
`fuel` of them. -/
def iterateUntil (step : ℚ → ℚ) (tolerance : ℚ) : ℕ → ℚ → ℚ
  | 0, x => x
  | fuel + 1, x =>
      if |step x - x| ≤ tolerance then step x
      else iterateUntil step tolerance fuel (step x)

/--
A guess to about `digits` binary digits after the point, from an iteration `step index` that
about doubles the correct digits when it works with enclosures of the index `index`, as Newton's
iteration does. It steps from `start` to about ten digits, and then one level for each doubling
of the digits. The enclosures of a level have `slope` more digits than its guess. Nothing is
proved about the result: it is a guess for `Increasing.inverseNear`.
-/
def iterateLevels (step : ℕ → ℚ → ℚ) (slope : ℕ) (start : ℚ) : ℕ → ℕ → ℚ
  | 0, _ => start
  | fuel + 1, digits =>
      if digits ≤ 10 then iterateUntil (step (slope + 12)) (1 / 2 ^ 6) 64 start
      else
        iterateUntil (step (slope + digits + 2)) (1 / 2 ^ (digits / 2)) 4
          (iterateLevels step slope start fuel (digits / 2 + 2))

namespace Increasing

variable {lo hi : ℚ}

/-! ## The image of enclosures -/

/-- A rational cut to `[lo, hi]` is in the interval. -/
theorem clamp_mem (s : Increasing lo hi) (q : ℚ) :
    lo ≤ max lo (min hi q) ∧ max lo (min hi q) ≤ hi :=
  ⟨le_max_left _ _, max_le s.lt.le (min_le_left _ _)⟩

/-- At a rational of the interval, some enclosure among those at the indices
`2 ^ level * (start + 1)` is at most any positive width wide. -/
theorem exists_width_le (s : Increasing lo hi) {q : ℚ} (hq : lo ≤ q ∧ q ≤ hi) {width : ℚ}
    (hwidth : 0 < width) (start : ℕ) :
    ∃ level, (s.intervals q (2 ^ level * (start + 1))).hi -
      (s.intervals q (2 ^ level * (start + 1))).lo ≤ width := by
  obtain ⟨f, -, hconverges⟩ := s.exists_function
  exact exists_width_two_pow_le (hconverges q hq.1 hq.2) hwidth start

/-- An enclosure of the value at the rational `q`, cut to `[lo, hi]`, that is at most
`1 / 2 ^ n` wide: the first one from the index `n + 4` on, doubling the index. -/
def narrowAt (s : Increasing lo hi) (q : ℚ) (n : ℕ) : RationalInterval :=
  narrow (s.intervals (max lo (min hi q))) (1 / 2 ^ n) (n + 3)
    (s.exists_width_le (clamp_mem s q) (by positivity) (n + 3))

/-- `narrowAt q n` contains the value of an enclosed function at `q` cut to `[lo, hi]`, and it
is at most `1 / 2 ^ n` wide. -/
theorem narrowAt_spec (s : Increasing lo hi) {f : ℝ → ℝ} (hf : s.Encloses f) (q : ℚ) (n : ℕ) :
    (s.narrowAt q n).Contains (f ((max lo (min hi q) : ℚ) : ℝ)) ∧
      (s.narrowAt q n).hi - (s.narrowAt q n).lo ≤ 1 / 2 ^ n :=
  ⟨contains_narrow (fun m => (hf.2 _ (clamp_mem s q).1 (clamp_mem s q).2).contains m) _ _ _,
    narrow_width_le _ _ _ _⟩

/--
Enclosure `n` of `f x` for a real `x` known by the enclosures `X`: from the lower end of an
enclosure of `f` at the lower end of `X n` to the upper end of one at its upper end, both ends
cut to `[lo, hi]` and both enclosures at most `1 / 2 ^ n` wide. The two ends are rounded outward
to multiples of `2 ^ -(n + 2)`, which keeps them short.
-/
def image (s : Increasing lo hi) (X : ℕ → RationalInterval) (n : ℕ) : RationalInterval :=
  ⟨Interval.dyadicDown (n + 2 : ℕ) (s.narrowAt (X n).lo n).lo,
    Interval.dyadicUp (n + 2 : ℕ) (s.narrowAt (X n).hi n).hi⟩

/--
**The image of convergent enclosures under an increasing function.** For a function `f` that
strictly increases on `[lo, hi]`, with the convergent enclosures `s` at the rationals of the
interval, and enclosures `X` that converge to a real `x` of `[lo, hi]` at which `f` is
continuous within the interval, the enclosures `s.image X` converge to `f x`.
-/
theorem converges_image (s : Increasing lo hi) {f : ℝ → ℝ} (hf : s.Encloses f)
    {X : ℕ → RationalInterval} {x : ℝ} (hX : Converges X x)
    (hx : x ∈ Set.Icc (lo : ℝ) (hi : ℝ))
    (hcontinuous : ContinuousWithinAt f (Set.Icc (lo : ℝ) (hi : ℝ)) x) :
    Converges (s.image X) (f x) := by
  have hmem : ∀ q : ℚ, ((max lo (min hi q) : ℚ) : ℝ) ∈ Set.Icc (lo : ℝ) (hi : ℝ) := fun q =>
    mem_Icc (clamp_mem s q)
  have hbelow : ∀ n, ((max lo (min hi (X n).lo) : ℚ) : ℝ) ≤ x := fun n => by
    push_cast
    exact max_le hx.1 ((min_le_right _ _).trans (hX.contains n).1)
  have habove : ∀ n, x ≤ ((max lo (min hi (X n).hi) : ℚ) : ℝ) := fun n => by
    push_cast
    exact le_max_of_le_right (le_min hx.2 (hX.contains n).2)
  have hlower : Tendsto (fun n => ((max lo (min hi (X n).lo) : ℚ) : ℝ)) atTop (𝓝 x) := by
    have h := (tendsto_const_nhds (x := (lo : ℝ))).max
      ((tendsto_const_nhds (x := (hi : ℝ))).min hX.lo)
    rw [min_eq_right hx.2, max_eq_right hx.1] at h
    refine h.congr fun n => ?_
    push_cast
    rfl
  have hupper : Tendsto (fun n => ((max lo (min hi (X n).hi) : ℚ) : ℝ)) atTop (𝓝 x) := by
    have h := (tendsto_const_nhds (x := (lo : ℝ))).max
      ((tendsto_const_nhds (x := (hi : ℝ))).min hX.hi)
    rw [min_eq_right hx.2, max_eq_right hx.1] at h
    refine h.congr fun n => ?_
    push_cast
    rfl
  have hvalueLower : Tendsto (fun n => f ((max lo (min hi (X n).lo) : ℚ) : ℝ)) atTop
      (𝓝 (f x)) :=
    hcontinuous.tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hlower, Eventually.of_forall fun n => hmem _⟩)
  have hvalueUpper : Tendsto (fun n => f ((max lo (min hi (X n).hi) : ℚ) : ℝ)) atTop
      (𝓝 (f x)) :=
    hcontinuous.tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hupper, Eventually.of_forall fun n => hmem _⟩)
  have hpow : Tendsto (fun n : ℕ => (1 : ℝ) / 2 ^ n) atTop (𝓝 0) := by
    have hhalf := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)
    refine hhalf.congr fun n => ?_
    rw [one_div_pow]
  have hwidth : ∀ (q : ℚ) (n : ℕ),
      ((s.narrowAt q n).hi : ℝ) - ((s.narrowAt q n).lo : ℝ) ≤ 1 / 2 ^ n := fun q n => by
    have h := Rat.cast_le (K := ℝ).mpr (narrowAt_spec s hf q n).2
    push_cast at h
    exact h
  have hgrid : ∀ n : ℕ, (1 : ℝ) / 2 ^ (n + 2) ≤ 1 / 2 ^ n := fun n =>
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hdown : ∀ (q : ℚ) (n : ℕ),
      (q : ℝ) - 1 / 2 ^ n ≤ (Interval.dyadicDown (n + 2 : ℕ) q : ℝ) ∧
        (Interval.dyadicDown (n + 2 : ℕ) q : ℝ) ≤ (q : ℝ) := fun q n => by
    have hlower := Rat.cast_le (K := ℝ).mpr (Interval.sub_le_dyadicDown (n + 2) q)
    have hupper := Rat.cast_le (K := ℝ).mpr (Interval.dyadicDown_le (n + 2 : ℕ) q)
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] at hlower
    exact ⟨by linarith [hgrid n], hupper⟩
  have hup : ∀ (q : ℚ) (n : ℕ),
      (q : ℝ) ≤ (Interval.dyadicUp (n + 2 : ℕ) q : ℝ) ∧
        (Interval.dyadicUp (n + 2 : ℕ) q : ℝ) ≤ (q : ℝ) + 1 / 2 ^ n := fun q n => by
    have hlower := Rat.cast_le (K := ℝ).mpr (Interval.le_dyadicUp (n + 2 : ℕ) q)
    have hupper := Rat.cast_le (K := ℝ).mpr (Interval.dyadicUp_le_add (n + 2) q)
    rw [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] at hupper
    exact ⟨hlower, by linarith [hgrid n]⟩
  have hlo : ∀ n, ((s.image X n).lo : ℝ) ≤ f x := fun n =>
    (hdown _ n).2.trans ((narrowAt_spec s hf (X n).lo n).1.1.trans
      (hf.1.monotoneOn (hmem _) hx (hbelow n)))
  have hhi : ∀ n, f x ≤ ((s.image X n).hi : ℝ) := fun n =>
    ((hf.1.monotoneOn hx (hmem _) (habove n)).trans
      (narrowAt_spec s hf (X n).hi n).1.2).trans (hup _ n).1
  have hpow2 : Tendsto (fun n : ℕ => 2 * ((1 : ℝ) / 2 ^ n)) atTop (𝓝 0) := by
    simpa using hpow.const_mul 2
  refine ⟨fun n => ⟨hlo n, hhi n⟩, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n => f ((max lo (min hi (X n).lo) : ℚ) : ℝ) - 2 * (1 / 2 ^ n))
      (h := fun _ => f x) ?_ tendsto_const_nhds (fun n => ?_) hlo
    · simpa using hvalueLower.sub hpow2
    · have hcontains := (narrowAt_spec s hf (X n).lo n).1.2
      have hnarrow := hwidth (X n).lo n
      have hround := (hdown (s.narrowAt (X n).lo n).lo n).1
      change f ((max lo (min hi (X n).lo) : ℚ) : ℝ) - 2 * (1 / 2 ^ n) ≤
        (Interval.dyadicDown (n + 2 : ℕ) (s.narrowAt (X n).lo n).lo : ℝ)
      linarith
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => f x)
      (h := fun n => f ((max lo (min hi (X n).hi) : ℚ) : ℝ) + 2 * (1 / 2 ^ n))
      tendsto_const_nhds ?_ hhi (fun n => ?_)
    · simpa using hvalueUpper.add hpow2
    · have hcontains := (narrowAt_spec s hf (X n).hi n).1.1
      have hnarrow := hwidth (X n).hi n
      have hround := (hup (s.narrowAt (X n).hi n).hi n).2
      change (Interval.dyadicUp (n + 2 : ℕ) (s.narrowAt (X n).hi n).hi : ℝ) ≤
        f ((max lo (min hi (X n).hi) : ℚ) : ℝ) + 2 * (1 / 2 ^ n)
      linarith

end Increasing

end FloatLib.Numerics.Enclosure
