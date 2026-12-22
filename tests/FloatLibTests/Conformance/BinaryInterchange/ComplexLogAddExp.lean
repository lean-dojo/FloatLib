/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Complex.Elementary.LogAddExp
public import FloatLib.Floats.Formats.BinaryInterchange.Complex.Elementary.Roundoff
public import FloatLib.Floats.Formats.BinaryInterchange.Complex.Roundoff
public import FloatLib.Tactic.Roundoff

/-!
# The shifted logarithm of a sum of exponentials of complex numbers, at binary32 and binary16

`ExecComplex.logAddExp` and `ExecComplex.cumLogSumExp` on concrete values, the exact value
`ExecComplex.shiftedLogAddExp` that they approximate, and the bound that `roundoff` derives for a
part of `logAddExp`.

* `logAddExp (1 + i) (2 - i)` in either order, `logAddExp 0 0 = log 2`, an argument that the
  other absorbs, and two real parts that are the same infinity.
* In binary16, two imaginary parts further apart than the range of the format: a scan of two
  entries with real part `-∞`, which repeats its first entry, and two finite real parts, which
  give two NaNs.
* The arguments at which PyTorch's complex `logaddexp` gives another result: two real parts `-∞`,
  a NaN imaginary part beside a real part `-∞`, and two real parts `+∞`.
* Where the formula is not the principal logarithm: imaginary parts above `π` and below `-π`
  (`4 i` and `-4 i`), the cut (`1 ± 3 i` in both orders, and `∓3 i`), and the neighbourhood of a
  zero sum (`i π` rounded and `0`). Each has the exact statement beside the words.
* `cumLogSumExp` of three values, of a single value, and of `4 i` three times.
* The exact value: a logarithm of the sum for all finite arguments, the integer multiple of
  `2 π i`, the real case, and the left reduction of a list.
* `roundoff` bounds both parts of `logAddExp z w` for every IEEE descriptor.

The kernel evaluates `logAddExp` and `cumLogSumExp` at the listed words. The instances are
single values, and the theorems they use hold for all arguments that meet their premises.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.ComplexLogAddExp

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics ExecComplex

/-- A binary32 complex number from the words of its parts. -/
def single (re im : Nat) : ExecComplex FloatFormat.binary32 :=
  ⟨Model.ofNatBits re, Model.ofNatBits im⟩

/-- A binary16 complex number from the words of its parts. -/
def half (re im : Nat) : ExecComplex FloatFormat.binary16 :=
  ⟨Model.ofNatBits re, Model.ofNatBits im⟩

/-! ## Values -/

/-- `logAddExp (1 + i) (2 - i) = 1.9063238 - 0.6238286 i`, in either order of the arguments:
the argument with the larger real part is the one that is added. -/
example :
    logAddExp (single 0x3F800000 0x3F800000) (single 0x40000000 0xBF800000) =
        single 0x3FF4026B 0xBF1FB33C ∧
      logAddExp (single 0x40000000 0xBF800000) (single 0x3F800000 0x3F800000) =
        single 0x3FF4026B 0xBF1FB33C := by
  decide +kernel

/-- `logAddExp 0 0 = log 2`, and `logAddExp (-100 + i) (3 + 2 i) = 3 + 2 i`: the exponential of
the difference is below half an ulp of one. -/
example :
    logAddExp (single 0 0) (single 0 0) = single 0x3F317218 0 ∧
      logAddExp (single 0xC2C80000 0x3F800000) (single 0x40400000 0x40000000) =
        single 0x40400000 0x40000000 := by
  decide +kernel

/-- Two real parts that are the same infinity: `logAddExp (-∞) (-∞) = -∞`, the first argument,
and `logAddExp ∞ ∞ = ∞`, where the parts differ by zero, as for the real `Model.logAddExp`. The
running reduction of `-∞`, `-∞` and `1` is `-∞`, `-∞`, `1`. -/
example :
    logAddExp (single 0xFF800000 0) (single 0xFF800000 0) = single 0xFF800000 0 ∧
      logAddExp (single 0x7F800000 0) (single 0x7F800000 0) = single 0x7F800000 0 ∧
      cumLogSumExp [single 0xFF800000 0, single 0xFF800000 0, single 0x3F800000 0] =
        [single 0xFF800000 0, single 0xFF800000 0, single 0x3F800000 0] := by
  decide +kernel

/-- Two imaginary parts further apart than the range of binary16, `65504` and `-65504`. The scan
of `-∞ + 65504 i` and `-∞ - 65504 i` repeats its first entry, since both exponentials are zero.
At the finite real parts of `65504 i` and `1 - 65504 i` the imaginary difference rounds to an
infinity, and the result is two NaNs. -/
example :
    cumLogSumExp [half 0xFC00 0x7BFF, half 0xFC00 0xFBFF] =
        [half 0xFC00 0x7BFF, half 0xFC00 0x7BFF] ∧
      logAddExp (half 0 0x7BFF) (half 0x3C00 0xFBFF) = half 0x7E00 0x7E00 := by
  decide +kernel

/-- The arguments at which PyTorch's complex `logaddexp` differs. At two real parts `-∞` the
result is the first argument, in either order. A NaN imaginary part beside a real part `-∞` is
absorbed by an argument with a finite real part, in either order, and gives two NaNs beside a
second real part `-∞`. At `∞ + i` twice the result is `∞ + i`. -/
example :
    logAddExp (half 0xFC00 0x3C00) (half 0xFC00 0x4000) = half 0xFC00 0x3C00 ∧
      logAddExp (half 0xFC00 0x4000) (half 0xFC00 0x3C00) = half 0xFC00 0x4000 ∧
      logAddExp (half 0xFC00 0x7E00) (half 0x4200 0x3C00) = half 0x4200 0x3C00 ∧
      logAddExp (half 0x4200 0x3C00) (half 0xFC00 0x7E00) = half 0x4200 0x3C00 ∧
      logAddExp (half 0xFC00 0x3C00) (half 0xFC00 0x7E00) = half 0x7E00 0x7E00 ∧
      logAddExp (half 0x7C00 0x3C00) (half 0x7C00 0x3C00) = half 0x7C00 0x3C00 := by
  decide +kernel

/-! ## Where the formula is not the principal logarithm -/

/-- Imaginary parts above `π` and below `-π`: `logAddExp (4 i) (4 i) = log 2 + 4 i` and
`logAddExp (-4 i) (-4 i) = log 2 - 4 i`. The principal logarithms of the two sums have the
imaginary parts `4 - 2 π` and `2 π - 4`. -/
example :
    logAddExp (single 0 0x40800000) (single 0 0x40800000) = single 0x3F317218 0x40800000 ∧
      logAddExp (single 0 0xC0800000) (single 0 0xC0800000) = single 0x3F317218 0xC0800000 := by
  decide +kernel

/-- In exact arithmetic the formula at `z = w = 4 i` is `4 i + log 2`. -/
example : shiftedLogAddExp (4 * Complex.I) (4 * Complex.I) = 4 * Complex.I + Complex.log 2 := by
  norm_num [shiftedLogAddExp]

/-- That value is not the principal logarithm of `exp (4 i) + exp (4 i)`: its imaginary part `4`
is above `π`. -/
example : shiftedLogAddExp (4 * Complex.I) (4 * Complex.I) ≠
    Complex.log (Complex.exp (4 * Complex.I) + Complex.exp (4 * Complex.I)) := by
  intro h
  have hne : Complex.exp (4 * Complex.I) + Complex.exp (4 * Complex.I) ≠ 0 :=
    exp_add_exp_ne_zero_of_im_sub_eq_ratCast (q := 0) (by simp)
  have him := ((shiftedLogAddExp_eq_log_iff hne).mp h).2
  have hfour : (shiftedLogAddExp (4 * Complex.I) (4 * Complex.I)).im = 4 := by
    have harg : Complex.arg (2 : ℂ) = 0 := by
      have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [h2, Complex.arg_ofReal_of_nonneg (by norm_num)]
    norm_num [shiftedLogAddExp, Complex.log_im, harg]
  linarith [Real.pi_lt_four]

/-- It differs from the principal logarithm by an integer multiple of `2 π i`, as at every pair
of arguments whose exponentials do not cancel. -/
example : ∃ k : ℤ, shiftedLogAddExp (4 * Complex.I) (4 * Complex.I) =
    Complex.log (Complex.exp (4 * Complex.I) + Complex.exp (4 * Complex.I)) +
      k * (2 * Real.pi * Complex.I) :=
  exists_shiftedLogAddExp_eq_log_add
    (exp_add_exp_ne_zero_of_im_sub_eq_ratCast (q := 0) (by simp))

/-- On the cut. `exp (1 + 3 i) + exp (1 - 3 i) = 2 e cos 3` is negative. With `1 + 3 i` first the
imaginary part of the result is `π` rounded, and with `1 - 3 i` first it is `-π` rounded, on the
lower side of the cut. -/
example :
    logAddExp (single 0x3F800000 0x40400000) (single 0x3F800000 0xC0400000) =
        single 0x3FD76F78 0x40490FDB ∧
      logAddExp (single 0x3F800000 0xC0400000) (single 0x3F800000 0x40400000) =
        single 0x3FD76F78 0xC0490FDB := by
  decide +kernel

/-- Two imaginary parts in `(-π, π]` that are more than `π` apart: `logAddExp (-3 i) (3 i)` has
the imaginary part `-π` rounded, and `logAddExp (3 i) (-3 i)` has `π` rounded. -/
example :
    logAddExp (single 0 0xC0400000) (single 0 0x40400000) = single 0x3F2EDEF0 0xC0490FDB ∧
      logAddExp (single 0 0x40400000) (single 0 0xC0400000) = single 0x3F2EDEF0 0x40490FDB := by
  decide +kernel

/-- The formula at `-3 i` and `3 i` has the imaginary part `-π`. -/
example : (shiftedLogAddExp (-3 * Complex.I) (3 * Complex.I)).im = -Real.pi := by
  have hcos : Real.cos 3 < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_lt_four])
      (by linarith [Real.pi_gt_three])
  have htwo : (2 : ℂ) * Complex.cos 3 =
      Complex.exp (3 * Complex.I) + Complex.exp (-3 * Complex.I) := Complex.two_cos 3
  have hinv : Complex.exp (3 * Complex.I) * Complex.exp (-3 * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hfactor : 1 + Complex.exp (3 * Complex.I - -3 * Complex.I) =
      ((-2 * Real.cos 3 : ℝ) : ℂ) * Complex.exp (((3 - Real.pi : ℝ) : ℂ) * Complex.I) := by
    have hturn : Complex.exp (((3 - Real.pi : ℝ) : ℂ) * Complex.I) =
        -Complex.exp (3 * Complex.I) := by
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
    have hsplit : Complex.exp (3 * Complex.I - -3 * Complex.I) =
        Complex.exp (3 * Complex.I) * Complex.exp (3 * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hturn, hsplit]
    push_cast
    linear_combination (-Complex.exp (3 * Complex.I)) * htwo - hinv
  have hbranch : ¬ (-3 * Complex.I).re < (3 * Complex.I).re := by simp
  simp only [shiftedLogAddExp, hbranch, ↓reduceIte]
  rw [Complex.add_im, Complex.log_im, hfactor, Complex.arg_ofReal_mul (by linarith) _,
    Complex.exp_mul_I,
    Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩]
  have him : (-3 * Complex.I).im = -3 := by simp
  rw [him]
  ring

/-- The principal logarithm of the same sum has the imaginary part `π`. -/
example : (Complex.log (Complex.exp (-3 * Complex.I) + Complex.exp (3 * Complex.I))).im =
    Real.pi := by
  have hcos : Real.cos 3 < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_lt_four])
      (by linarith [Real.pi_gt_three])
  have htwo : (2 : ℂ) * Complex.cos 3 =
      Complex.exp (3 * Complex.I) + Complex.exp (-3 * Complex.I) := Complex.two_cos 3
  have hsum : Complex.exp (-3 * Complex.I) + Complex.exp (3 * Complex.I) =
      ((2 * Real.cos 3 : ℝ) : ℂ) := by
    push_cast
    rw [htwo, add_comm]
  rw [Complex.log_im, hsum, Complex.arg_ofReal_of_neg (by linarith)]

/-- At a zero sum the formula returns its first argument: `exp (i π) + exp 0 = 0`, and the
formula at `i π` and `0` is `i π`. -/
example : shiftedLogAddExp (Real.pi * Complex.I) 0 = Real.pi * Complex.I := by
  simp [shiftedLogAddExp, Complex.exp_neg, Complex.exp_pi_mul_I]

/-- Next to a zero sum. `π` rounded to binary32 is above `π`, so `exp (i π) + exp 0` at that
word is about `-8.7e-8 i` and does not vanish. With `i π` first the result is
`-16.25 + 4.712 i`, one turn above the principal logarithm, whose imaginary part is next to
`-π / 2`. With `0` first it is `-16.25 - 1.571 i`. -/
example :
    logAddExp (single 0 0x40490FDB) (single 0 0) = single 0xC1820524 0x4096CBE4 ∧
      logAddExp (single 0 0) (single 0 0x40490FDB) = single 0xC1820524 0xBFC90FDB := by
  decide +kernel

/-! ## The running reduction -/

/-- The running reduction of `1 + i`, `2 - i` and `3 i`. -/
example :
    cumLogSumExp [single 0x3F800000 0x3F800000, single 0x40000000 0xBF800000,
        single 0 0x40400000] =
      [single 0x3F800000 0x3F800000, single 0x3FF4026B 0xBF1FB33C,
        single 0x3FE256C9 0xBF33FA8C] := by
  decide +kernel

/-- A single value is returned unchanged, also when its imaginary part is above `π`, and the
running reduction of `4 i` three times is `4 i`, `log 2 + 4 i`, `log 3 + 4 i`: the imaginary
part stays `4`. -/
example :
    cumLogSumExp [single 0 0x40800000] = [single 0 0x40800000] ∧
      cumLogSumExp [single 0 0x40800000, single 0 0x40800000, single 0 0x40800000] =
        [single 0 0x40800000, single 0x3F317218 0x40800000, single 0x3F8C9F54 0x40800000] := by
  decide +kernel

/-- The running reduction has the length of the list, and its last entry is the reduction of
the whole list. -/
example (z : ExecComplex FloatFormat.binary32) (rest : List (ExecComplex FloatFormat.binary32)) :
    (cumLogSumExp (z :: rest)).length = rest.length + 1 ∧
      (cumLogSumExp (z :: rest)).getLast? = some (rest.foldl logAddExp z) :=
  ⟨by rw [length_cumLogSumExp, List.length_cons], getLast?_cumLogSumExp z rest⟩

/-- A scan of entries with real part `-∞` and imaginary parts that are not NaN (`expVanishes`)
repeats its first entry, in every format. -/
example (fmt : FloatFormat) (z w : ExecComplex fmt) (hz : expVanishes z = true)
    (hw : expVanishes w = true) : cumLogSumExp [z, w, z] = [z, z, z] :=
  cumLogSumExp_of_expVanishes z [w, z] hz (by simp [hz, hw])

/-! ## The exact value -/

/-- In exact arithmetic `m + log (1 + exp (n - m))` is a logarithm of `exp m + exp n` where
`1 + exp (n - m)` does not vanish. -/
example (m n : ℂ) (h : 1 + Complex.exp (n - m) ≠ 0) :
    Complex.exp (m + Complex.log (1 + Complex.exp (n - m))) = Complex.exp m + Complex.exp n :=
  exp_add_log_one_add_exp h

/-- At real arguments the formula is the real `log (exp x + exp y)`, the principal logarithm. -/
example (x y : ℝ) : shiftedLogAddExp x y = (Real.log (Real.exp x + Real.exp y) : ℝ) :=
  shiftedLogAddExp_ofReal x y

/-- At finite binary32 arguments the exact value of the formula is a logarithm of the sum of the
exponentials, with no premise on the sum. -/
example (z w : ExecComplex FloatFormat.binary32) (hz : isFinite z = true)
    (hw : isFinite w = true) :
    Complex.exp (shiftedLogAddExp (toComplex z) (toComplex w)) =
      Complex.exp (toComplex z) + Complex.exp (toComplex w) :=
  exp_shiftedLogAddExp_toComplex hz hw

/-- The comparison of two finite real parts selects the branch of the exact formula: where the
real part of `z` is below that of `w`, `logAddExp z w` adds to `w`. -/
example (z w : ExecComplex FloatFormat.binary32) (hz : Model.isFinite z.re = true)
    (hw : Model.isFinite w.re = true) (hlt : (toComplex z).re < (toComplex w).re) :
    logAddExp z w = w + log1p (exp (z - w)) := by
  have hvanish : expVanishes z = false := by
    simp [expVanishes, Model.isInfinite_eq_false_of_isFinite_eq_true _ hz]
  rw [logAddExp, hvanish, Bool.false_and, realBelow_eq_decide hz hw, decide_eq_true hlt]
  rfl

/-- The left reduction of three values in exact arithmetic is a logarithm of the sum of their
exponentials when neither partial sum vanishes. -/
example (a b c : ℂ) (h1 : Complex.exp a + Complex.exp b ≠ 0)
    (h2 : Complex.exp a + Complex.exp b + Complex.exp c ≠ 0) :
    Complex.exp ([b, c].foldl shiftedLogAddExp a) =
      Complex.exp a + Complex.exp b + Complex.exp c := by
  rw [exp_foldl_shiftedLogAddExp]
  · simp [add_assoc]
  · intro k hk
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by
      simp only [List.length_cons, List.length_nil] at hk
      omega
    rcases hcases with rfl | rfl | rfl
    · simp
    · simpa using h1
    · simpa [add_assoc] using h2

/-! ## The bound that `roundoff` derives -/

/-- The real part of `logAddExp z w`: the reference is the real part of
`m + log (1 + exp (n - m))` in the parts of the arguments, in the branch that the comparison of
their real parts selects. -/
roundoff theorem logAddExp_re :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z w : ExecComplex fmt) =>
    Model.toReal (logAddExp z w).re

/-- The imaginary part of `logAddExp z w`, through the principal argument of
`1 + exp (n - m)`. -/
roundoff theorem logAddExp_im :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (z w : ExecComplex fmt) =>
    Model.toReal (logAddExp z w).im

-- The rules and the generated bounds rest on the three standard axioms only.
run_cmd do
  for name in [``toReal_logAddExp_re, ``toReal_logAddExp_im, ``toReal_shiftedDifference_re,
      ``toReal_shiftedDifference_im, ``logAddExp_of_expVanishes, ``cumLogSumExp_of_expVanishes,
      ``exp_add_log_one_add_exp,
      ``exp_shiftedLogAddExp, ``exists_shiftedLogAddExp_eq_log_add, ``shiftedLogAddExp_eq_log_iff,
      ``shiftedLogAddExp_eq_log_of_abs_im_sub_le, ``shiftedLogAddExp_ofReal,
      ``exp_add_exp_ne_zero_of_im_sub_eq_ratCast, ``exp_shiftedLogAddExp_toComplex,
      ``exp_foldl_shiftedLogAddExp, ``realBelow_eq_decide,
      ``toReal_log1p_re, ``toReal_log1p_im, ``isFinite_log1p_re, ``isFinite_log1p_im,
      ``logAddExp_re, ``logAddExp_im] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Conformance.BinaryInterchange.ComplexLogAddExp
