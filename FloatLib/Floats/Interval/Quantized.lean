/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Enclosure.Interval.Bounds
public import FloatLib.Floats.Interval.Rounders
public import Mathlib.Analysis.SpecialFunctions.Artanh -- shake: keep (public reexport)
import FloatLib.Numerics.Enclosure.Elementary.Slopes
meta import Mathlib.Tactic.DSimpPercent

/-!
# Quantized real intervals and unbounded division enclosures

This layer is for real-valued enclosure proofs. An interval is propagated over `ℝ` or `EReal`, and
then each endpoint is moved outward by a `Rounder`, which is a pair of maps below and above the
identity. With `formatRounder` the new endpoints lie on a Flocq-style $(\beta,\mathtt{fexp})$ grid
(`genericFormat_roundDown`, `genericFormat_roundUp`). The enclosure theorems use only the two
inequalities of the `Rounder`, so they hold for every rounder, the identity maps included. On their
own they don't say that an endpoint is representable.

A typical proof goes like this:

- start from a real interval $x\in[\mathtt{lo},\mathtt{hi}]$,
- propagate it through arithmetic or a monotone nonlinear function,
- round each new endpoint outward with a `Rounder`, using `formatRounder` for a representable grid.

Because the layer is about real values and not bit-level IEEE execution, it has no NaN payloads,
signed-zero rules, or status flags. Division returns an `EReal` interval, so a denominator interval
that contains zero can still be enclosed by $[-\infty,+\infty]$.

The endpoint formulas, outward rounding, and inclusion property are described in S. M. Rump,
[Verification methods: Rigorous results using floating-point
arithmetic](https://doi.org/10.1017/S096249291000005X), *Acta Numerica* 19 (2010), §§5.1-5.5.
-/

@[expose] public section

namespace FloatLib.Floats.Interval

/-- A closed real interval $[\mathtt{lo},\mathtt{hi}]$, empty when `hi < lo`. -/
structure RInterval where
  /-- Lower endpoint. -/
  lo : ℝ
  /-- Upper endpoint. -/
  hi : ℝ

namespace RInterval

/-- Membership predicate: $x\in I$ means
$I.\mathtt{lo}\le x\le I.\mathtt{hi}$. -/
def Mem (I : RInterval) (x : ℝ) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

/-- Enable $x\in I$ notation for real intervals. -/
instance : Membership ℝ RInterval where
  mem I x := I.Mem x

/-- Unfold membership:
$x\in I\iff I.\mathtt{lo}\le x\land x\le I.\mathtt{hi}$. -/
@[simp, grind =] theorem mem_iff (I : RInterval) (x : ℝ) : x ∈ I ↔ I.lo ≤ x ∧ x ≤ I.hi :=
  Iff.rfl

/-- Degenerate interval $[x,x]$. -/
@[inline] def point (x : ℝ) : RInterval := ⟨x, x⟩

/-- Membership in a point interval is equality. -/
theorem mem_point (x y : ℝ) : x ∈ point y ↔ x = y := by
  change x ∈ Set.Icc y y ↔ x = y
  simp only [Set.Icc_self, Set.mem_singleton_iff]

/-- Interval negation:
$-[\mathtt{lo},\mathtt{hi}]=[-\mathtt{hi},-\mathtt{lo}]$. -/
@[inline] def neg (I : RInterval) : RInterval := ⟨-I.hi, -I.lo⟩

/-- Outward-rounded interval addition, using the provided endpoint `Rounder`. -/
@[inline] def add (R : Rounder) (A B : RInterval) : RInterval :=
  ⟨R.down (A.lo + B.lo), R.up (A.hi + B.hi)⟩

/-- Outward-rounded interval subtraction, implemented as $A+(-B)$. -/
@[inline] def sub (R : Rounder) (A B : RInterval) : RInterval :=
  add R A (neg B)

/--
Maximum absolute endpoint magnitude:
$\max(|\mathtt{lo}|,|\mathtt{hi}|)$.

For a member of the interval, this bounds its absolute value. It is useful for even functions such
as `Real.cosh`, whose maximum over an interval occurs at an endpoint of largest magnitude.
-/
noncomputable def absMax (I : RInterval) : ℝ :=
  max |I.lo| |I.hi|

/-- If $x\in I$, then $|x|\le\operatorname{absMax}(I)$. -/
theorem abs_le_absMax {I : RInterval} {x : ℝ} (hx : x ∈ I) :
    |x| ≤ absMax I := by
  -- `abs` is convex on ℝ; max on an interval occurs at endpoints.
  exact abs_le_max_abs_abs hx.1 hx.2

/-- Outward-rounded multiplication using the four products of the endpoint pairs. -/
noncomputable def mul (R : Rounder) (A B : RInterval) : RInterval :=
  let lower := Numerics.Interval.minOfFour
    (A.lo * B.lo) (A.lo * B.hi) (A.hi * B.lo) (A.hi * B.hi)
  let upper := Numerics.Interval.maxOfFour
    (A.lo * B.lo) (A.lo * B.hi) (A.hi * B.lo) (A.hi * B.hi)
  ⟨R.down lower, R.up upper⟩

/-- Soundness of `add`: membership is preserved by real addition. -/
theorem mem_add {R : Rounder} {A B : RInterval} {x y : ℝ}
    (hx : x ∈ A) (hy : y ∈ B) :
    x + y ∈ add R A B :=
  ⟨(R.down_le _).trans (add_le_add hx.1 hy.1), (add_le_add hx.2 hy.2).trans (R.le_up _)⟩

/-- Soundness of `sub`: membership is preserved by real subtraction. -/
theorem mem_sub {R : Rounder} {A B : RInterval} {x y : ℝ}
    (hx : x ∈ A) (hy : y ∈ B) :
    x - y ∈ sub R A B := by
  have hy' : -y ∈ neg B := ⟨neg_le_neg hy.2, neg_le_neg hy.1⟩
  simpa [sub, sub_eq_add_neg] using mem_add (R := R) hx hy'

/-- Soundness of `mul`: every product of members lies between the rounded corner bounds. -/
theorem mem_mul {R : Rounder} {A B : RInterval} {x y : ℝ}
    (hx : x ∈ A) (hy : y ∈ B) :
    x * y ∈ mul R A B := by
  have hbounds := Numerics.Interval.mul_bounds_Icc A.lo A.hi B.lo B.hi x y
    (show x ∈ Set.Icc A.lo A.hi from hx)
    (show y ∈ Set.Icc B.lo B.hi from hy)
  constructor
  · exact le_trans (R.down_le _) hbounds.1
  · exact le_trans hbounds.2 (R.le_up _)

/-- Apply `f` to both endpoints and round them outward. This encloses the image when `f` is
monotone on the interval. -/
def mapEndpoints (R : Rounder) (f : ℝ → ℝ) (A : RInterval) : RInterval :=
  ⟨R.down (f A.lo), R.up (f A.hi)⟩

/-- A monotone function on the input interval lies between the rounded endpoint values. -/
theorem mem_mapEndpoints {R : Rounder} {f : ℝ → ℝ} {A : RInterval} {x : ℝ}
    (hf : MonotoneOn f (Set.Icc A.lo A.hi)) (hx : x ∈ A) : f x ∈ mapEndpoints R f A := by
  have hle := hx.1.trans hx.2
  exact ⟨(R.down_le _).trans (hf (Set.left_mem_Icc.mpr hle) hx hx.1),
    (hf hx (Set.right_mem_Icc.mpr hle) hx.2).trans (R.le_up _)⟩

/-- Outward-rounded interval enclosure for `Real.exp`, using monotonicity. -/
noncomputable def exp (R : Rounder) (A : RInterval) : RInterval :=
  dsimp% only [mapEndpoints] mapEndpoints R Real.exp A

/-- Soundness of `exp`: membership is preserved by `Real.exp`. -/
theorem mem_exp {R : Rounder} {A : RInterval} {x : ℝ} (hx : x ∈ A) :
    Real.exp x ∈ exp R A :=
  mem_mapEndpoints (R := R) (Real.exp_monotone.monotoneOn _) hx

/-- Outward-rounded interval enclosure for the monotone function `Real.tanh`. -/
noncomputable def tanh (R : Rounder) (A : RInterval) : RInterval :=
  dsimp% only [mapEndpoints] mapEndpoints R Real.tanh A

/-- Soundness of `tanh`: membership is preserved by `Real.tanh`. -/
theorem mem_tanh {R : Rounder} {A : RInterval} {x : ℝ} (hx : x ∈ A) :
    Real.tanh x ∈ tanh R A :=
  mem_mapEndpoints (R := R) (Numerics.Interval.tanh_monotone.monotoneOn _) hx

/-- Outward-rounded interval enclosure for `Real.sqrt`. It is informative when $0\le\mathtt{lo}$. -/
noncomputable def sqrt (R : Rounder) (A : RInterval) : RInterval :=
  dsimp% only [mapEndpoints] mapEndpoints R Real.sqrt A

/--
Soundness of `sqrt`: membership is preserved by `Real.sqrt`.

`Real.sqrt` is monotone on all of `ℝ` (it sends every nonpositive input to `0`), so no sign
hypothesis on `A` is needed. The nonnegativity remark on `sqrt` only says when the enclosure is
informative.
-/
theorem mem_sqrt {R : Rounder} {A : RInterval} {x : ℝ} (hx : x ∈ A) :
    Real.sqrt x ∈ sqrt R A :=
  mem_mapEndpoints (R := R) (Real.sqrt_monotone.monotoneOn _) hx

/-- Apply `Real.log` to both endpoints and round outward. When `0 < A.lo`, `mem_log` shows
that the result encloses the image of the interval. -/
noncomputable def log (R : Rounder) (A : RInterval) : RInterval :=
  dsimp% only [mapEndpoints] mapEndpoints R Real.log A

/-- Soundness of `log`: membership is preserved by `Real.log` on positive intervals. -/
theorem mem_log {R : Rounder} {A : RInterval} {x : ℝ} (hA : 0 < A.lo) (hx : x ∈ A) :
    Real.log x ∈ log R A :=
  mem_mapEndpoints (R := R) (Real.strictMonoOn_log.monotoneOn.mono fun _ h => hA.trans_le h.1) hx

end RInterval

/-!
## Extended-real intervals (for division by an interval containing 0)
-/

/--
An `EReal` interval `[lo,hi]`.

We use this for operations like division where a single interval may need to represent unbounded
results (`-∞`/`+∞`) in a sound-but-coarse way.
-/
structure EInterval where
  /-- Lower endpoint. -/
  lo : EReal
  /-- Upper endpoint. -/
  hi : EReal

section

namespace EInterval

/-- Membership predicate: `x ∈ I` means `I.lo ≤ x ≤ I.hi` in `EReal`. -/
def Mem (I : EInterval) (x : EReal) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

/-- Enable `x ∈ I` notation for `EReal` intervals. -/
instance : Membership EReal EInterval where
  mem I x := I.Mem x

/-- Unfold membership: `x ∈ I ↔ I.lo ≤ x ∧ x ≤ I.hi`. -/
@[simp, grind =] theorem mem_iff (I : EInterval) (x : EReal) : x ∈ I ↔ I.lo ≤ x ∧ x ≤ I.hi :=
  Iff.rfl

/-- Top interval `[-∞,+∞]` (the most conservative enclosure). -/
noncomputable def top : EInterval := ⟨⊥, ⊤⟩

/-- Every value lies in `top = [-∞,+∞]`. -/
theorem mem_top (x : EReal) : x ∈ top := by
  simp [top]

/-- Embed a real interval into an extended-real interval. -/
@[inline] def ofRInterval (I : RInterval) : EInterval := ⟨(I.lo : EReal), (I.hi : EReal)⟩

/--
Embedding an interval into `EReal` preserves membership of real values.
-/
theorem mem_ofRInterval (I : RInterval) (x : ℝ) :
    ((x : ℝ) : EReal) ∈ ofRInterval I ↔ x ∈ I := by
  simp [ofRInterval]

end EInterval

namespace RInterval

open EInterval

/-!
Division whose result may be unbounded.

If the denominator interval contains `0`, the enclosure is `[-∞,+∞]`. Otherwise the four endpoint
quotients enclose the quotient.
-/
/--
Outward-rounded interval division as an `EReal` enclosure.

If the denominator interval contains `0`, we return `EInterval.top = [-∞,+∞]`. Otherwise we
outward-round the minimum and maximum of the four endpoint quotients.
-/
noncomputable def div (R : Rounder) (A B : RInterval) : EInterval :=
  if _h0 : (B.lo ≤ 0 ∧ 0 ≤ B.hi) then
    EInterval.top
  else
    let lower := Numerics.Interval.minOfFour
      (A.lo / B.lo) (A.lo / B.hi) (A.hi / B.lo) (A.hi / B.hi)
    let upper := Numerics.Interval.maxOfFour
      (A.lo / B.lo) (A.lo / B.hi) (A.hi / B.lo) (A.hi / B.hi)
    EInterval.ofRInterval ⟨R.down lower, R.up upper⟩

/--
Soundness of `div` in the nonzero-denominator case (`0 ∉ B`): the four outward-rounded corner
quotients enclose the true real quotient `x/y` (as an `EReal`).
-/
private theorem mem_div_of_nozero {R : Rounder} {A B : RInterval} {x y : ℝ}
    (hx : x ∈ A) (hy : y ∈ B) (h0 : ¬ (B.lo ≤ 0 ∧ 0 ≤ B.hi)) :
    ((x / y : ℝ) : EReal) ∈ (div R A B) := by
  have hside : B.hi < 0 ∨ 0 < B.lo := by
    by_contra h
    exact h0 ⟨not_lt.mp (not_or.mp h).2, not_lt.mp (not_or.mp h).1⟩
  have hbounds := Numerics.Interval.div_bounds_Icc A.lo A.hi B.lo B.hi x y
    (show x ∈ Set.Icc A.lo A.hi from hx)
    (show y ∈ Set.Icc B.lo B.hi from hy)
    hside
  rw [div, dite_eq_right h0]
  apply (EInterval.mem_ofRInterval _ _).2
  exact And.intro
    (le_trans (R.down_le _) hbounds.1)
    (le_trans hbounds.2 (R.le_up _))

/--
Soundness of `div` without any hypothesis on the denominator interval.

When `B` contains zero the result is `EInterval.top`, which contains everything. Otherwise the four
outward-rounded corner quotients enclose `x / y`. Division by zero itself is Lean's totalized
`x / 0 = 0`, and the top interval contains that too.
-/
theorem mem_div {R : Rounder} {A B : RInterval} {x y : ℝ}
    (hx : x ∈ A) (hy : y ∈ B) :
    ((x / y : ℝ) : EReal) ∈ (div R A B) := by
  by_cases h0 : B.lo ≤ 0 ∧ 0 ≤ B.hi
  · rw [div, dite_eq_left h0]
    exact EInterval.mem_top _
  · exact mem_div_of_nozero hx hy h0

end RInterval

end

end FloatLib.Floats.Interval
