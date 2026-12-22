/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLib.Tactic.Roundoff.Extension -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.BinaryInterchange.Complex.Elementary.Exponential
public import FloatLib.Floats.Formats.BinaryInterchange.Complex.Elementary.Logarithm
public import FloatLib.Floats.Formats.BinaryInterchange.Complex.Semantics
public import FloatLib.Floats.Formats.BinaryInterchange.Model.RealSemantics
public import FloatLib.Floats.Formats.BinaryInterchange.Operations.Compare.Finite
public import FloatLib.Numerics.Reduction.Running
public import Mathlib.Analysis.Real.Pi.Irrational
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import FloatLib.Tactic.Roundoff.Extension

/-!
# The shifted logarithm of a sum of exponentials of complex numbers

`ExecComplex.logAddExp z w` evaluates the shifted formula

`m + log1p (exp (n - m))`,

where `m` is the argument with the larger real part and `n` the other one, so that the exact
exponential of `n - m` has a modulus of at most one. `ExecComplex.cumLogSumExp` is the left scan
of a list by it.

Two arguments with real part `-∞` and imaginary parts that are not NaN (`expVanishes`) give `m`
unchanged, the first argument: both exponentials are zero, so the angle of their sum cannot be
determined, and the formula is not evaluated (`logAddExp_of_expVanishes`). So a scan of entries
with real part `-∞` repeats its first entry up to the first entry with another real part, for
every imaginary part that is not a NaN (`cumLogSumExp_of_expVanishes`).

Two real parts `+∞` differ by zero in `n - m` (`shiftedDifference`), as two equal finite ones do,
where the rounded difference `∞ - ∞` would be a NaN. So the formula keeps its form along equal
real parts, `m + log1p (exp (i (n.im - m.im)))`. At two real arguments `-∞` the result is `-∞`
and at two `+∞` it is `+∞`, as the real `Model.logAddExp` gives. A NaN comes before both rules:
beside two real parts that are the same infinity, a NaN imaginary part makes the imaginary part of
`n - m` a NaN, and the result is two NaNs.

Everywhere else each part of `n - m` is the rounded difference. Two imaginary parts further apart
than the range of the format differ by an infinity, or by a NaN in a format without infinities;
`exp` of that exponent is two NaNs, and so is the result, as in PyTorch's `logaddexp`, which
subtracts in the same way. The exception is a real part of `n - m` that is `-∞` too, where `exp`
is zero (C23 G.6.4.1) and the result is `m`: in binary16 at `65504 + 65504 i` and
`-65504 - 65504 i` both parts of the difference round to `-∞`.

## Where PyTorch differs

PyTorch's complex `logaddexp` evaluates the same formula, and it orders two equal finite real
parts in the same way. It tests for a NaN before the two infinity cases, so at two real parts that
are the same infinity and a NaN imaginary part both give two NaNs. Apart from rounding, PyTorch
2.13 on a CPU gives another result at three kinds of arguments:

* At two real parts `-∞` and imaginary parts that are not NaN it returns its second argument.
  The result here is the first one, which is the `m` of the formula at every two equal real
  parts, so that one rule selects `m` everywhere and a scan keeps the value it has accumulated.
  PyTorch's `logcumsumexp` starts from `-∞ + 0 i` and returns that value up to the first entry
  with another real part.
* A NaN in any part of either argument gives two NaNs there. Here a NaN goes through the four
  operations, and `exp` is zero at a real part `-∞` even beside a NaN (C23 G.6.4.1). So
  `-∞ + NaN i` is absorbed by an argument with a finite real part, and gives two NaNs beside one
  with real part `-∞`.
* At two real parts `+∞` and imaginary parts that are not NaN it returns
  `log (exp z + exp w)`. At `∞ + i` twice that is `∞ + (π / 4) i`, and the result here is
  `∞ + i`.

## The exact value

In exact arithmetic the formula is `shiftedLogAddExp z w`. It is a logarithm of the sum of the
exponentials, and it need not be the principal one:

* `exp_shiftedLogAddExp`: `exp (shiftedLogAddExp z w) = exp z + exp w` where the sum does not
  vanish. Two finite arguments never cancel, since their imaginary parts are rational and `π` is
  not (`exp_shiftedLogAddExp_toComplex`). Where the sum vanishes the formula returns `m`.
* `exists_shiftedLogAddExp_eq_log_add`: so it is `Complex.log (exp z + exp w) + k (2 π i)` for
  an integer `k`. At `z = w = 4 i` it is `log 2 + 4 i`, and the principal logarithm is
  `log 2 + (4 - 2 π) i`.
* `shiftedLogAddExp_eq_log_iff`: it is the principal logarithm exactly when its imaginary part
  lies in `(-π, π]`.
* `shiftedLogAddExp_eq_log_of_abs_im_sub_le`: that holds when both imaginary parts lie in
  `(-π, π]` and are at most `π` apart. The imaginary part of the result then lies between that
  of `m` and the mean of the two. Real arguments are a case of it, where the formula is
  `Real.log (Real.exp x + Real.exp y)` (`shiftedLogAddExp_ofReal`).

Two imaginary parts in `(-π, π]` that are further apart can give the other logarithm. At
`z = -3 i` and `w = 3 i` the sum `2 cos 3` is negative, the formula returns
`log (-2 cos 3) - π i`, and the principal logarithm has `+π i`.

`exp_foldl_shiftedLogAddExp` is the same statement for a list: the left reduction is a logarithm
of the sum of all the exponentials, as long as no partial sum vanishes.

## The rounded value

The result is not correctly rounded. Four operations round: the difference and the sum round
each part once, and `exp` and `log1p` round each part of their exact results once. For finite
real parts the comparison selects the branch of `shiftedLogAddExp` at the exact arguments
(`realBelow_eq_decide`). At a finite real part of `z` the rules `toReal_logAddExp_re` and
`toReal_logAddExp_im` state each part as the part of that branch, and
`toReal_shiftedDifference_re` and `toReal_shiftedDifference_im` read the exponent at a finite
real part as the rounded difference, so `roundoff` bounds it with the rules of
`Complex.Roundoff` and `Complex.Elementary.Roundoff`.
The bound grows where `exp z + exp w` cancels, next to `n - m = i π`, where the function has its
singularity.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace ExecComplex

variable {fmt : FloatFormat}

/-! ## The exact value -/

/--
The exact value of the shifted formula for `log (exp z + exp w)`: `m + log (1 + exp (n - m))`
for the argument `m` with the larger real part, the first one where neither is larger.

It is a logarithm of `exp z + exp w` where that sum does not vanish (`exp_shiftedLogAddExp`), and
the principal one exactly when its imaginary part lies in `(-π, π]`
(`shiftedLogAddExp_eq_log_iff`).
-/
noncomputable def shiftedLogAddExp (z w : ℂ) : ℂ :=
  if z.re < w.re then w + Complex.log (1 + Complex.exp (z - w))
  else z + Complex.log (1 + Complex.exp (w - z))

/-- In exact arithmetic `m + log (1 + exp (n - m))` is a logarithm of `exp m + exp n`, where
`1 + exp (n - m)` does not vanish. -/
theorem exp_add_log_one_add_exp {m n : ℂ} (h : 1 + Complex.exp (n - m) ≠ 0) :
    Complex.exp (m + Complex.log (1 + Complex.exp (n - m))) = Complex.exp m + Complex.exp n := by
  rw [Complex.exp_add, Complex.exp_log h, mul_add, mul_one, ← Complex.exp_add]
  congr 2
  ring

/-- Where `exp m + exp n` does not vanish, neither does `1 + exp (n - m)`. -/
private theorem one_add_exp_sub_ne_zero {m n : ℂ} (h : Complex.exp m + Complex.exp n ≠ 0) :
    1 + Complex.exp (n - m) ≠ 0 := by
  intro hzero
  apply h
  have hfactor : Complex.exp m + Complex.exp n = Complex.exp m * (1 + Complex.exp (n - m)) := by
    rw [mul_add, mul_one, ← Complex.exp_add]
    congr 2
    ring
  rw [hfactor, hzero, mul_zero]

/-- **The shifted formula is a logarithm of the sum.** Where `exp z + exp w` does not vanish,
`exp (shiftedLogAddExp z w) = exp z + exp w`. -/
theorem exp_shiftedLogAddExp {z w : ℂ} (h : Complex.exp z + Complex.exp w ≠ 0) :
    Complex.exp (shiftedLogAddExp z w) = Complex.exp z + Complex.exp w := by
  unfold shiftedLogAddExp
  split
  · rw [exp_add_log_one_add_exp (one_add_exp_sub_ne_zero (by rwa [add_comm])), add_comm]
  · exact exp_add_log_one_add_exp (one_add_exp_sub_ne_zero h)

/-- Where `exp z + exp w` does not vanish, the shifted formula is the principal logarithm of the
sum plus an integer multiple of `2 π i`. -/
theorem exists_shiftedLogAddExp_eq_log_add {z w : ℂ}
    (h : Complex.exp z + Complex.exp w ≠ 0) :
    ∃ k : ℤ, shiftedLogAddExp z w =
      Complex.log (Complex.exp z + Complex.exp w) + k * (2 * Real.pi * Complex.I) :=
  Complex.exp_eq_exp_iff_exists_int.mp (by rw [exp_shiftedLogAddExp h, Complex.exp_log h])

/-- **Where the shifted formula is the principal logarithm.** Where `exp z + exp w` does not
vanish, `shiftedLogAddExp z w = Complex.log (exp z + exp w)` exactly when the imaginary part of
`shiftedLogAddExp z w` lies in `(-π, π]`. -/
theorem shiftedLogAddExp_eq_log_iff {z w : ℂ} (h : Complex.exp z + Complex.exp w ≠ 0) :
    shiftedLogAddExp z w = Complex.log (Complex.exp z + Complex.exp w) ↔
      (shiftedLogAddExp z w).im ∈ Set.Ioc (-Real.pi) Real.pi := by
  constructor
  · intro heq
    rw [heq, Complex.log_im]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  · intro him
    rw [← exp_shiftedLogAddExp h, Complex.log_exp him.1 him.2]

/-- For `d` in the closed left half-plane with `0 ≤ d.im ≤ π`, the argument of `1 + exp d` lies
between zero and `d.im / 2`. -/
private theorem arg_one_add_exp_of_im_nonneg {d : ℂ} (hre : d.re ≤ 0) (h0 : 0 ≤ d.im)
    (hπ : d.im ≤ Real.pi) (hu : 1 + Complex.exp d ≠ 0) :
    0 ≤ Complex.arg (1 + Complex.exp d) ∧ Complex.arg (1 + Complex.exp d) ≤ d.im / 2 := by
  have hρ1 : Real.exp d.re ≤ 1 := Real.exp_le_one_iff.mpr hre
  have hc : 0 ≤ Real.cos (d.im / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hs : 0 ≤ Real.sin (d.im / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hsin : Real.sin d.im = 2 * Real.sin (d.im / 2) * Real.cos (d.im / 2) := by
    rw [← Real.sin_two_mul]
    congr 1
    ring
  refine ⟨Complex.arg_nonneg_iff.mpr ?_, ?_⟩
  · rw [Complex.add_im, Complex.one_im, zero_add, Complex.exp_im, hsin]
    positivity
  -- Rotating by `-d.im / 2` leaves a number in the closed fourth quadrant.
  have hrotate : (1 + Complex.exp d) * Complex.exp (((-(d.im / 2) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-(d.im / 2) : ℝ) : ℂ) * Complex.I) +
        (Real.exp d.re : ℂ) * Complex.exp (((d.im / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [add_mul, one_mul]
    congr 1
    have hexp : Complex.exp d = (Real.exp d.re : ℂ) *
        (Complex.exp (((d.im / 2 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((d.im / 2 : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      apply Complex.ext <;> simp
    have hcancel : Complex.exp (((d.im / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-(d.im / 2) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      push_cast
      ring
    rw [hexp, mul_assoc, mul_assoc, hcancel, mul_one]
  set v := (1 + Complex.exp d) * Complex.exp (((-(d.im / 2) : ℝ) : ℂ) * Complex.I) with hv
  have hvre : v.re = (1 + Real.exp d.re) * Real.cos (d.im / 2) := by
    rw [hrotate, Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  have hvim : v.im = (Real.exp d.re - 1) * Real.sin (d.im / 2) := by
    rw [hrotate, Complex.add_im, Complex.exp_ofReal_mul_I_im, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    ring
  have hvne : v ≠ 0 := mul_ne_zero hu (Complex.exp_ne_zero _)
  have hvarg : -(Real.pi / 2) ≤ Complex.arg v ∧ Complex.arg v ≤ 0 := by
    refine ⟨Complex.neg_pi_div_two_le_arg_iff.mpr (Or.inl ?_), ?_⟩
    · rw [hvre]
      positivity
    · by_contra hpos
      have him : 0 < v.im := by
        rcases (Complex.arg_nonneg_iff.mp (not_le.mp hpos).le).lt_or_eq with h | h
        · exact h
        · have hreal : v = ((v.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h])
          have hnonneg : 0 ≤ v.re := by rw [hvre]; positivity
          rw [hreal, Complex.arg_ofReal_of_nonneg hnonneg] at hpos
          exact absurd le_rfl hpos
      rw [hvim] at him
      nlinarith
  have hunit : Complex.arg (Complex.exp (((d.im / 2 : ℝ) : ℂ) * Complex.I)) = d.im / 2 := by
    rw [Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hproduct : 1 + Complex.exp d = v * Complex.exp (((d.im / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [hv, mul_assoc, ← Complex.exp_add]
    have hzero : ((-(d.im / 2) : ℝ) : ℂ) * Complex.I + ((d.im / 2 : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast
      ring
    rw [hzero, Complex.exp_zero, mul_one]
  rw [hproduct, (Complex.arg_mul_eq_add_arg_iff hvne (Complex.exp_ne_zero _)).mpr
    (by rw [hunit]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩), hunit]
  linarith

/-- For `d` in the closed left half-plane with `-π ≤ d.im ≤ 0`, the argument of `1 + exp d` lies
between `d.im / 2` and zero. -/
private theorem arg_one_add_exp_of_im_nonpos {d : ℂ} (hre : d.re ≤ 0) (h0 : d.im ≤ 0)
    (hπ : -Real.pi ≤ d.im) (hu : 1 + Complex.exp d ≠ 0) :
    d.im / 2 ≤ Complex.arg (1 + Complex.exp d) ∧ Complex.arg (1 + Complex.exp d) ≤ 0 := by
  have hconj : 1 + Complex.exp ((starRingEnd ℂ) d) = (starRingEnd ℂ) (1 + Complex.exp d) := by
    rw [map_add, map_one, Complex.exp_conj]
  have h := arg_one_add_exp_of_im_nonneg (d := (starRingEnd ℂ) d) (by simpa using hre)
    (by simpa using h0) (by simpa using neg_le.mp hπ)
    (by rw [hconj]; exact (map_ne_zero _).mpr hu)
  rw [hconj, Complex.arg_conj] at h
  have hne : Complex.arg (1 + Complex.exp d) ≠ Real.pi := by
    intro hpi
    have hneg := (Complex.arg_eq_pi_iff.mp hpi).1
    rw [Complex.add_re, Complex.one_re, Complex.exp_re] at hneg
    have hρ1 : Real.exp d.re ≤ 1 := Real.exp_le_one_iff.mpr hre
    nlinarith [Real.neg_one_le_cos d.im, Real.exp_pos d.re]
  simp only [hne, ↓reduceIte, Complex.conj_im] at h
  constructor <;> linarith [h.1, h.2]

/-- For `n` with a real part of at most that of `m`, both imaginary parts in `(-π, π]` and at
most `π` apart, the imaginary part of `m + log (1 + exp (n - m))` lies in `(-π, π]`: it is
between that of `m` and the mean of the two. -/
private theorem add_log_one_add_exp_im_mem {m n : ℂ} (hre : n.re ≤ m.re)
    (hm : m.im ∈ Set.Ioc (-Real.pi) Real.pi) (hn : n.im ∈ Set.Ioc (-Real.pi) Real.pi)
    (hsub : |n.im - m.im| ≤ Real.pi) (hu : 1 + Complex.exp (n - m) ≠ 0) :
    (m + Complex.log (1 + Complex.exp (n - m))).im ∈ Set.Ioc (-Real.pi) Real.pi := by
  rw [Complex.add_im, Complex.log_im]
  have hdre : (n - m).re ≤ 0 := by rw [Complex.sub_re]; linarith
  have hdim : (n - m).im = n.im - m.im := Complex.sub_im n m
  obtain ⟨hlo, hhi⟩ := abs_le.mp hsub
  rcases le_total 0 (n.im - m.im) with hsign | hsign
  · obtain ⟨h0, h1⟩ := arg_one_add_exp_of_im_nonneg hdre (by rwa [hdim]) (by rwa [hdim]) hu
    rw [hdim] at h1
    exact ⟨by linarith [hm.1], by linarith [hm.2, hn.2]⟩
  · obtain ⟨h0, h1⟩ := arg_one_add_exp_of_im_nonpos hdre (by rwa [hdim]) (by rwa [hdim]) hu
    rw [hdim] at h0
    exact ⟨by linarith [hm.1, hn.1], by linarith [hm.2]⟩

/-- **A condition on the arguments.** When both imaginary parts lie in `(-π, π]` and are at most
`π` apart, and `exp z + exp w` does not vanish, the shifted formula is the principal logarithm
of the sum. -/
theorem shiftedLogAddExp_eq_log_of_abs_im_sub_le {z w : ℂ}
    (hz : z.im ∈ Set.Ioc (-Real.pi) Real.pi) (hw : w.im ∈ Set.Ioc (-Real.pi) Real.pi)
    (hsub : |z.im - w.im| ≤ Real.pi) (h : Complex.exp z + Complex.exp w ≠ 0) :
    shiftedLogAddExp z w = Complex.log (Complex.exp z + Complex.exp w) := by
  refine (shiftedLogAddExp_eq_log_iff h).mpr ?_
  unfold shiftedLogAddExp
  split
  · rename_i hlt
    exact add_log_one_add_exp_im_mem hlt.le hw hz hsub
      (one_add_exp_sub_ne_zero (by rwa [add_comm]))
  · rename_i hge
    exact add_log_one_add_exp_im_mem (not_lt.mp hge) hz hw (by rwa [abs_sub_comm])
      (one_add_exp_sub_ne_zero h)

/-- At real arguments the shifted formula is the real `log (exp x + exp y)`. -/
theorem shiftedLogAddExp_ofReal (x y : ℝ) :
    shiftedLogAddExp x y = (Real.log (Real.exp x + Real.exp y) : ℝ) := by
  have hsum : Complex.exp x + Complex.exp y = ((Real.exp x + Real.exp y : ℝ) : ℂ) := by
    push_cast
    rfl
  have hpos : 0 < Real.exp x + Real.exp y := by positivity
  have hne : Complex.exp x + Complex.exp y ≠ 0 := by
    rw [hsum]
    exact_mod_cast hpos.ne'
  rw [shiftedLogAddExp_eq_log_of_abs_im_sub_le (by simp [Real.pi_pos, Real.pi_pos.le])
    (by simp [Real.pi_pos, Real.pi_pos.le]) (by simp [Real.pi_pos.le]) hne, hsum,
    Complex.ofReal_log hpos.le]

/-- The exponentials of two complex numbers whose imaginary parts differ by a rational do not
cancel: they would differ by an odd multiple of `π`, which is irrational. -/
theorem exp_add_exp_ne_zero_of_im_sub_eq_ratCast {z w : ℂ} {q : ℚ} (h : z.im - w.im = q) :
    Complex.exp z + Complex.exp w ≠ 0 := by
  intro hzero
  have hexp : Complex.exp z = Complex.exp (w + Real.pi * Complex.I) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    exact eq_neg_of_add_eq_zero_left hzero
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at him
  have hpi : Real.pi * (2 * k + 1) = q := by rw [← h, him]; ring
  have hodd : (2 * (k : ℝ) + 1) ≠ 0 := by
    have hint : (2 * k + 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast hint
  have hrat : Real.pi = ((q / (2 * k + 1) : ℚ) : ℝ) := by
    push_cast
    rw [eq_div_iff hodd]
    exact hpi
  exact irrational_pi.ne_rat _ hrat

/-- In exact arithmetic the left reduction of a list by the shifted formula is a logarithm of the
sum of the exponentials of its entries, as long as no partial sum vanishes. -/
theorem exp_foldl_shiftedLogAddExp (z : ℂ) (rest : List ℂ)
    (h : ∀ k ≤ rest.length, Complex.exp z + ((rest.take k).map Complex.exp).sum ≠ 0) :
    Complex.exp (rest.foldl shiftedLogAddExp z) =
      Complex.exp z + (rest.map Complex.exp).sum := by
  induction rest generalizing z with
  | nil => simp
  | cons w rest ih =>
      have hstep : Complex.exp (shiftedLogAddExp z w) = Complex.exp z + Complex.exp w :=
        exp_shiftedLogAddExp (by simpa using h 1 (by simp))
      rw [List.foldl_cons, ih, hstep, List.map_cons, List.sum_cons, add_assoc]
      intro k hk
      rw [hstep, add_assoc]
      simpa using h (k + 1) (by simpa using hk)

/-! ## The rounded value -/

/-- Whether the real part of `z` is below that of `w`. A NaN is below nothing. -/
@[inline] def realBelow (z w : ExecComplex fmt) : Bool :=
  decide (Model.compare z.re w.re = some .lt)

/--
Whether `exp z` is zero: the real part of `z` is `-∞` and its imaginary part is not a NaN. The
angle of the zero is not determined.
-/
@[inline] def expVanishes (z : ExecComplex fmt) : Bool :=
  Model.isInfinite z.re && Model.signBit z.re && !Model.isNaN z.im

/--
The exponent `n - m` of the shifted formula, where the real part of `n` is not above that of `m`:
the rounded difference of the parts, except that two real parts that are the same infinity differ
by `+0`, as two equal finite ones do, where their rounded difference would be a NaN.
-/
@[inline] def shiftedDifference (n m : ExecComplex fmt) : ExecComplex fmt :=
  ⟨if Model.isInfinite n.re && Model.compare n.re m.re == some .eq then Model.zero fmt false
    else Model.sub n.re m.re, Model.sub n.im m.im⟩

/--
The shifted formula for the logarithm of a sum of two exponentials: `m + log1p (exp (n - m))` for
the argument `m` with the larger real part, the first one where neither is larger.

Its exact value is `shiftedLogAddExp`, a logarithm of `exp z + exp w` that need not be the
principal one. Each of the four operations rounds, so the result is not that value rounded once.
Where both real parts are `-∞` and no imaginary part is a NaN (`expVanishes`) the result is `z`.
Two real parts `+∞` differ by zero (`shiftedDifference`), so there the result is
`z + log1p (exp (i (w.im - z.im)))`, the formula along equal real parts. Two imaginary parts
further apart than the range of the format give two NaNs, unless the real part of the difference
is `-∞` too, where the result is the argument with the larger real part.
-/
def logAddExp (z w : ExecComplex fmt) : ExecComplex fmt :=
  if expVanishes z && expVanishes w then z
  else if realBelow z w then w + log1p (exp (z - w)) else z + log1p (exp (shiftedDifference w z))

/--
The left scan of a list by `logAddExp`: entry `k` of the result is `logAddExp` reduced from the
left over the first `k + 1` entries (`cumLogSumExp_cons`). The first entry is the first entry of
the list, unchanged. It is `Numerics.runningReduction` by `logAddExp`, which is written by
structural recursion so that the kernel evaluates it.

In exact arithmetic entry `k` is a logarithm of the sum of the first `k + 1` exponentials where
no partial sum vanishes (`exp_foldl_shiftedLogAddExp`), not always the principal one.
-/
def cumLogSumExp (values : List (ExecComplex fmt)) : List (ExecComplex fmt) :=
  Numerics.runningReduction logAddExp values

/-- The running reduction of a nonempty list is its scan by `logAddExp` from its first entry. -/
theorem cumLogSumExp_cons (z : ExecComplex fmt) (rest : List (ExecComplex fmt)) :
    cumLogSumExp (z :: rest) = rest.scanl logAddExp z :=
  Numerics.runningReduction_cons logAddExp z rest

/-- Where both arguments have real part `-∞` and an imaginary part that is not a NaN
(`expVanishes`), `logAddExp` returns its first argument unchanged. -/
theorem logAddExp_of_expVanishes {z w : ExecComplex fmt} (hz : expVanishes z = true)
    (hw : expVanishes w = true) : logAddExp z w = z := by
  simp [logAddExp, hz, hw]

/-- A scan of entries with real part `-∞` and imaginary parts that are not NaN (`expVanishes`)
repeats its first entry: every entry of the result has real part `-∞` and the imaginary part of
the first. -/
theorem cumLogSumExp_of_expVanishes (z : ExecComplex fmt) (rest : List (ExecComplex fmt))
    (hz : expVanishes z = true) (hrest : ∀ w ∈ rest, expVanishes w = true) :
    cumLogSumExp (z :: rest) = List.replicate (rest.length + 1) z := by
  rw [cumLogSumExp_cons]
  induction rest with
  | nil => simp
  | cons w rest ih =>
      rw [List.scanl_cons, logAddExp_of_expVanishes hz (hrest w (by simp)),
        ih (fun v hv => hrest v (by simp [hv])), List.length_cons]
      rfl

/-- The running reduction has one entry for each entry of the list. -/
theorem length_cumLogSumExp (values : List (ExecComplex fmt)) :
    (cumLogSumExp values).length = values.length :=
  Numerics.length_runningReduction logAddExp values

/-- The last entry of the running reduction is the reduction of the whole list. -/
theorem getLast?_cumLogSumExp (z : ExecComplex fmt) (rest : List (ExecComplex fmt)) :
    (cumLogSumExp (z :: rest)).getLast? = some (rest.foldl logAddExp z) :=
  Numerics.getLast?_runningReduction logAddExp z rest

/-- For finite real parts the comparison selects the branch that `shiftedLogAddExp` takes at the
exact arguments. -/
theorem realBelow_eq_decide {z w : ExecComplex fmt} (hz : Model.isFinite z.re = true)
    (hw : Model.isFinite w.re = true) :
    realBelow z w = decide ((toComplex z).re < (toComplex w).re) := by
  unfold realBelow
  exact decide_eq_decide.mpr (Model.compare_eq_some_lt_iff_toReal_lt_of_isFinite _ _ hz hw)

/-- **Finite arguments never cancel.** At finite arguments the exact value of the shifted formula
is a logarithm of the sum of the exponentials, with no premise on the sum: the imaginary parts
are rational, and the sum vanishes only where they differ by an odd multiple of `π`. -/
theorem exp_shiftedLogAddExp_toComplex {z w : ExecComplex fmt} (hz : isFinite z = true)
    (hw : isFinite w = true) :
    Complex.exp (shiftedLogAddExp (toComplex z) (toComplex w)) =
      Complex.exp (toComplex z) + Complex.exp (toComplex w) := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp
    (by rw [Model.Algebraic.toRat?_isSome_eq_isFinite, ((isFinite_eq_true_iff z).1 hz).2] :
      (Model.toRat? z.im).isSome)
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
    (by rw [Model.Algebraic.toRat?_isSome_eq_isFinite, ((isFinite_eq_true_iff w).1 hw).2] :
      (Model.toRat? w.im).isSome)
  refine exp_shiftedLogAddExp (exp_add_exp_ne_zero_of_im_sub_eq_ratCast (q := p - q) ?_)
  change Model.toReal z.im - Model.toReal w.im = _
  rw [Model.Algebraic.toReal_of_toRat?_eq_some hp, Model.Algebraic.toReal_of_toRat?_eq_some hq]
  push_cast
  rfl

/-- At a finite real part of `n`, the real part of the exponent has the value of the rounded
difference of the real parts. -/
@[roundoff_rule] theorem toReal_shiftedDifference_re (n m : ExecComplex fmt)
    (hn : Model.isFinite n.re = true) :
    Model.toReal (shiftedDifference n m).re = Model.toReal (Model.sub n.re m.re) := by
  simp [shiftedDifference, Model.isInfinite_eq_false_of_isFinite_eq_true _ hn]

/-- The imaginary part of the exponent is the rounded difference of the imaginary parts. -/
@[roundoff_rule] theorem toReal_shiftedDifference_im (n m : ExecComplex fmt) :
    Model.toReal (shiftedDifference n m).im = Model.toReal (Model.sub n.im m.im) := rfl

/-- At a finite real part of `z`, the real part of `logAddExp` is that of the branch the
comparison of the real parts selects. -/
@[roundoff_rule] theorem toReal_logAddExp_re (z w : ExecComplex fmt)
    (hz : Model.isFinite z.re = true) :
    Model.toReal (logAddExp z w).re =
      Model.toReal (if realBelow z w then (w + log1p (exp (z - w))).re
        else (z + log1p (exp (shiftedDifference w z))).re) := by
  have hvanish : expVanishes z = false := by
    simp [expVanishes, Model.isInfinite_eq_false_of_isFinite_eq_true _ hz]
  simp only [logAddExp, hvanish, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

/-- At a finite real part of `z`, the imaginary part of `logAddExp` is that of the branch the
comparison of the real parts selects. -/
@[roundoff_rule] theorem toReal_logAddExp_im (z w : ExecComplex fmt)
    (hz : Model.isFinite z.re = true) :
    Model.toReal (logAddExp z w).im =
      Model.toReal (if realBelow z w then (w + log1p (exp (z - w))).im
        else (z + log1p (exp (shiftedDifference w z))).im) := by
  have hvanish : expVanishes z = false := by
    simp [expVanishes, Model.isInfinite_eq_false_of_isFinite_eq_true _ hz]
  simp only [logAddExp, hvanish, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

end ExecComplex
end FloatLib.Floats.Formats.BinaryInterchange
