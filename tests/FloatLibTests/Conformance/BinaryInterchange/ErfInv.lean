/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.ErfInv
public import FloatLib.Numerics.Enclosure.Elementary.Image
public import FloatLib.Tactic.Roundoff

/-!
# The inverse error function at named formats, and the family of increasing functions

`Model.erfInv` rounds `Numerics.erfInv x`, the inverse of the error function, once where the
result is certified, for every IEEE descriptor and every finite argument of magnitude below one.
Its enclosures are an instance of `Enclosure.Increasing.inverseNear`, the inverse of a strictly
increasing function that is known by enclosures at the rationals.

* The family on a second function: the cube root of two from the cubes of rationals, by the
  search of `Increasing.inverse`, evaluated in Lean's kernel.
* The image of enclosures under an increasing function, `Increasing.image`: `exp √2` from the
  enclosures of `exp` at the rationals, evaluated in Lean's kernel.
* The real function, and the theorems in binary32 and binary64.
* Values in binary32 with their certificates: at `1 / 2`, `1 / 4`, `-3 / 4` and `0.1`, at the
  largest number below one, where the result is `3.8325`, at the least positive and the least
  normal number, in three directions at `1 / 2`, and in binary64.
* The special values, and the bounds that `roundoff` derives.

The kernel evaluates the function at the listed words. A listed certificate makes the word the
real result rounded once, by `erfInv_eq_roundReal`.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.ErfInv

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics Model

/-- A binary32 word. -/
def single (bits : Nat) : Model FloatFormat.binary32 := Model.ofNatBits bits

/-- A binary64 word. -/
def double (bits : Nat) : Model FloatFormat.binary64 := Model.ofNatBits bits

/-! ## The inverse of a strictly increasing function -/

/-- The cubes of the rationals of `[0, 2]`: exact enclosures of the function `x ^ 3`, which
strictly increases there. -/
def cubes : Enclosure.Increasing 0 2 :=
  ⟨fun q _ => RationalInterval.point (q ^ 3), by norm_num, fun x => x ^ 3,
    fun a ha _ _ hab => pow_lt_pow_left₀ hab (by simpa using ha.1) (by norm_num),
    fun q _ _ => by
      have h := RationalInterval.Converges.const (q ^ 3)
      rwa [Rat.cast_pow] at h⟩

/-- `cubes` encloses the function `x ^ 3`. -/
theorem cubes_encloses : cubes.Encloses fun x : ℝ => x ^ 3 :=
  ⟨fun a ha _ _ hab => pow_lt_pow_left₀ hab (by simpa using ha.1) (by norm_num),
    fun q _ _ => by
      have h := RationalInterval.Converges.const (q ^ 3)
      rwa [Rat.cast_pow] at h⟩

/-- The search for the solution of `x ^ 3 = 2` in `[0, 2]` gives enclosures that converge to
the cube root of two, and enclosure `n` is at most `1 / 2 ^ n` wide. -/
example (n : ℕ) :
    RationalInterval.Converges (cubes.inverse 2) ((2 : ℝ) ^ ((1 : ℝ) / 3)) ∧
      ((cubes.inverse 2 n).hi : ℝ) - ((cubes.inverse 2 n).lo : ℝ) ≤ 1 / 2 ^ n := by
  have hmem : (2 : ℝ) ^ ((1 : ℝ) / 3) ∈ Set.Icc (((0 : ℚ) : ℝ)) (((2 : ℚ) : ℝ)) := by
    refine ⟨by simpa using Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _, ?_⟩
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 : ℝ) / 3 ≤ 1)
    simpa using h
  have hcube : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = ((2 : ℚ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact ⟨cubes.converges_inverse cubes_encloses hmem hcube,
    (cubes.inverse_spec cubes_encloses hmem hcube n).2⟩

/-- In Lean's kernel: enclosure `20` of the cube root of two has cubes on both sides of two and
is at most `2 ^ -20` wide. With a guess of `63 / 50` the same holds for the enclosure around
the guess, and with a bad guess of `1` the search takes over. -/
example :
    (cubes.inverse 2 20).lo ^ 3 ≤ 2 ∧ 2 ≤ (cubes.inverse 2 20).hi ^ 3 ∧
      (cubes.inverse 2 20).hi - (cubes.inverse 2 20).lo ≤ 1 / 2 ^ 20 ∧
      cubes.inverseNear 2 (fun _ => 63 / 50) (fun _ => 0) 6 = ⟨4007 / 3200, 4057 / 3200⟩ ∧
      cubes.inverseNear 2 (fun _ => 1) (fun _ => 0) 20 = cubes.inverse 2 20 := by
  decide +kernel

/-! ## The image of enclosures under an increasing function -/

/-- The exponential function with its enclosures at the rationals of `[0, 2]`. -/
def exponential : Enclosure.Increasing 0 2 :=
  ⟨Enclosure.exp, by norm_num, Real.exp, Real.exp_strictMono.strictMonoOn _,
    fun q _ _ => Enclosure.converges_exp q⟩

/-- `exponential` encloses the exponential function. -/
theorem exponential_encloses : exponential.Encloses Real.exp :=
  ⟨Real.exp_strictMono.strictMonoOn _, fun q _ _ => Enclosure.converges_exp q⟩

/-- Enclosures of `√2`. -/
def sqrtTwo (n : ℕ) : RationalInterval :=
  (RationalInterval.point 2).sqrt (n + 2)

/-- The enclosures of `√2` converge. -/
theorem converges_sqrtTwo : RationalInterval.Converges sqrtTwo (√(2 : ℝ)) := by
  have h := (RationalInterval.Converges.const 2).sqrt (fun _ => by simp [RationalInterval.point])
    (precision := fun n => n + 2) (Filter.tendsto_add_atTop_nat 2)
  have hcast : ((2 : ℚ) : ℝ) = 2 := by norm_num
  rw [hcast] at h
  exact h

/-- The image of the enclosures of `√2` under the exponential function converges to `exp √2`. -/
example : RationalInterval.Converges (exponential.image sqrtTwo) (Real.exp √2) := by
  have hmem : √(2 : ℝ) ∈ Set.Icc (((0 : ℚ) : ℝ)) (((2 : ℚ) : ℝ)) := by
    have h : √(2 : ℝ) ≤ √(2 ^ 2 : ℝ) := Real.sqrt_le_sqrt (by norm_num)
    rw [Real.sqrt_sq (by norm_num)] at h
    exact ⟨by rw [Rat.cast_zero]; exact Real.sqrt_nonneg 2, by rw [Rat.cast_ofNat]; exact h⟩
  exact exponential.converges_image exponential_encloses converges_sqrtTwo hmem
    Real.continuous_exp.continuousWithinAt

/-- In Lean's kernel: enclosure `30` of `exp √2 = 4.11325037878…` is around that number and at
most `2 ^ -20` wide. -/
example :
    (exponential.image sqrtTwo 30).lo ≤ 41132503788 / 10 ^ 10 ∧
      41132503787 / 10 ^ 10 ≤ (exponential.image sqrtTwo 30).hi ∧
      (exponential.image sqrtTwo 30).hi - (exponential.image sqrtTwo 30).lo ≤ 1 / 2 ^ 20 := by
  decide +kernel

/-! ## The real function -/

/-- The inverse error function is Mathlib's `Function.invFun` of the error function, by
definition. The two are inverse to each other on `(-1, 1)` and on the reals, and `erfInv y` has
the sign of `y`. -/
example (x y : ℝ) (hy : |y| < 1) :
    FloatLib.Numerics.erfInv y = Function.invFun FloatLib.Numerics.erf y ∧
      FloatLib.Numerics.erf (FloatLib.Numerics.erfInv y) = y ∧
      FloatLib.Numerics.erfInv (FloatLib.Numerics.erf x) = x ∧
      FloatLib.Numerics.erfInv (-y) = -FloatLib.Numerics.erfInv y ∧
      (0 < FloatLib.Numerics.erfInv y ↔ 0 < y) :=
  ⟨rfl, erf_erfInv hy, erfInv_erf x, FloatLib.Numerics.erfInv_neg hy, erfInv_pos_iff hy⟩

/-- The inverse error function strictly increases on `(-1, 1)`. -/
example (u v : ℝ) (hu : |u| < 1) (hv : |v| < 1) (huv : u < v) :
    FloatLib.Numerics.erfInv u < FloatLib.Numerics.erfInv v :=
  (erfInv_lt_iff hu).mpr (by rw [erf_erfInv hv]; exact huv)

/-! ## The theorems at named formats -/

/-- In binary64 and in every direction, a certified `erfInv` of a finite argument of magnitude
below one is `Numerics.erfInv q` rounded once, and a nonzero argument meets the contract of one
rounding with its sign. -/
example (x : Model FloatFormat.binary64) (q : ℚ) (hq : toRat? x = some q) (hne : q ≠ 0)
    (hmagnitude : |q| < 1) (mode : IEEERoundingMode)
    (hcertified : erfInvCertified x mode = true) :
    erfInv x mode =
        roundReal FloatFormat.binary64 mode (FloatLib.Numerics.erfInv q) (signBit x) ∧
      RoundsTo FloatFormat.binary64 mode (FloatLib.Numerics.erfInv q) (decide (q < 0))
        (erfInv x mode) :=
  ⟨erfInv_eq_roundReal (by decide) hq hmagnitude mode hcertified,
    erfInv_roundsTo (by decide) hq hne hmagnitude mode hcertified⟩

/-- In binary32 and in every direction, `erfInv` is finite and within `u |v| + 2 η` of
`v = erfInv x` where `v` is at least half of `limitTolerance` below the largest finite number
in magnitude. -/
example (x : Model FloatFormat.binary32) (hx : isFinite x = true) (hmagnitude : |toReal x| < 1)
    (mode : IEEERoundingMode)
    (hrange : |FloatLib.Numerics.erfInv (toReal x)| +
      (AlgebraicRounding.limitTolerance FloatFormat.binary32 : ℝ) / 2 ≤
        toReal (posMaxFinite FloatFormat.binary32)) :
    isFinite (erfInv x mode) = true ∧
      MixedError (toReal (erfInv x mode)) (FloatLib.Numerics.erfInv (toReal x))
        (unitRoundoffIn FloatFormat.binary32 mode)
        (2 * underflowErrorIn FloatFormat.binary32 mode) :=
  erfInv_finite_rounding (by decide) hx hmagnitude hrange mode

/-- The enclosures behind the function converge to `Numerics.erfInv q` at every rational of
magnitude below one. -/
example (q : ℚ) (hq : |q| < 1) :
    RationalInterval.Converges (Enclosure.erfInv q) (FloatLib.Numerics.erfInv q) :=
  Enclosure.converges_erfInv hq

/-! ## Values -/

/-- `erfInv (1 / 2) = 0.47693628`, `erfInv (1 / 4) = 0.22531206`, `erfInv (-3 / 4) = -0.81341985`
and `erfInv 0.1 = 0.088855991`, each certified. -/
example :
    erfInvChecked (single 0x3F000000) = (single 0x3EF430FE, true) ∧
      erfInvChecked (single 0x3E800000) = (single 0x3E66B834, true) ∧
      erfInvChecked (single 0xBF400000) = (single 0xBF503C48, true) ∧
      erfInvChecked (single 0x3DCCCCCD) = (single 0x3DB5FA21, true) := by
  decide +kernel

/-- At the largest number below one the result is `3.8325067`. At the least positive number
`2 ^ -149` it is that number, the nearest to `√π / 2` times it, and at the least normal number it
is `0x716FE2` times `2 ^ -149`. All three are certified. -/
example :
    erfInvChecked (single 0x3F7FFFFF) = (single 0x407547CB, true) ∧
      erfInvChecked (single 0x00000001) = (single 0x00000001, true) ∧
      erfInvChecked (single 0x00800000) = (single 0x00716FE2, true) := by
  decide +kernel

/-- The directions at `1 / 2`, and binary64 at `1 / 2`, at `0.1` and at the largest number below
one, where the result is `5.8635…`. -/
example :
    erfInvChecked (single 0x3F000000) .down = (single 0x3EF430FD, true) ∧
      erfInvChecked (single 0x3F000000) .up = (single 0x3EF430FE, true) ∧
      erfInvChecked (double 0x3FE0000000000000) = (double 0x3FDE861FBB24C00A, true) ∧
      erfInvChecked (double 0x3FB999999999999A) = (double 0x3FB6BF442539FD74, true) ∧
      erfInvChecked (double 0x3FEFFFFFFFFFFFFF) = (double 0x4017744F8F74E94A, true) := by
  decide +kernel

/-- Special values: `erfInv (±0) = ±0`, `erfInv (±1) = ±∞`, the default NaN at `2` and at `+∞`,
and a NaN gives that NaN quieted. -/
example :
    erfInv (single 0x00000000) = single 0x00000000 ∧
      erfInv (single 0x80000000) = single 0x80000000 ∧
      erfInv (single 0x3F800000) = single 0x7F800000 ∧
      erfInv (single 0xBF800000) = single 0xFF800000 ∧
      erfInv (single 0x40000000) = single 0x7FC00000 ∧
      erfInv (single 0x7F800000) = single 0x7FC00000 ∧
      erfInv (single 0x7FA00001) = single 0x7FE00001 := by
  decide +kernel

/-! ## `roundoff` -/

/-- One call of `erfInv` at an argument of magnitude below one, in the mixed form: the unit
roundoff of the format times `|erfInv x|`, plus twice the underflow allowance, for a finite
result. -/
roundoff mixed theorem erfInv_mixed :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x : Model fmt)
      (hmagnitude : |Model.toReal x| < 1) (hout : isFinite (erfInv x) = true) =>
    Model.toReal (erfInv x)

/-- The same call in the absolute analysis. -/
roundoff theorem erfInv_bound :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x : Model fmt)
      (hmagnitude : |Model.toReal x| < 1) (hout : isFinite (erfInv x) = true) =>
    Model.toReal (erfInv x)

/-- `erfInv` of a computed product: the error of the product is propagated with the slope bound
`3 / (1 - max |a| |x|)` of `abs_erfInv_sub_erfInv_le`. -/
roundoff theorem erfInv_of_product :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x y : Model fmt)
      (hcomputed : |Model.toReal (Model.mul x y)| < 1)
      (hexact : |Model.toReal x * Model.toReal y| < 1)
      (hout : isFinite (erfInv (Model.mul x y)) = true) =>
    Model.toReal (erfInv (Model.mul x y))

-- The theorems and the generated bounds rest on the three standard axioms only.
run_cmd do
  for name in [``erfInv_eq_roundReal, ``erfInv_roundsTo, ``erfInv_finite_rounding,
      ``erfInv_rounding, ``abs_toReal_erfInv_sub_le, ``isFinite_erfInv_of_mixedError,
      ``FloatLib.Numerics.erfInv_error, ``FloatLib.Numerics.MixedError.erfInv,
      ``Enclosure.converges_erfInv, ``Enclosure.Increasing.converges_inverse,
      ``Enclosure.Increasing.converges_inverseNear, ``Enclosure.Increasing.inverse_spec,
      ``abs_erfInv_sub_erfInv_le, ``cubes_encloses, ``Enclosure.Increasing.converges_image,
      ``exponential_encloses, ``converges_sqrtTwo, ``erfInv_mixed, ``erfInv_bound,
      ``erfInv_of_product] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Conformance.BinaryInterchange.ErfInv
