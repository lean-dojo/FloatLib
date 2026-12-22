/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.GammaThrough
public import FloatLib.Tactic.Roundoff

/-!
# The Hurwitz zeta function at named formats

`Model.zeta` rounds `Numerics.zeta s q = ∑ (i + q) ^ (-s)` once where the result is certified,
for every IEEE descriptor and finite arguments `s > 1` and `q > 0`. Its enclosures are the
second instance of the Euler–Maclaurin family, after the digamma function.

* The real function: the series, Mathlib's Riemann zeta function at `q = 1`, and the expansion
  at a large second argument. The powers `a ^ t` at rationals, by enclosures.
* The theorems in binary32 and binary64.
* Values in binary32 with their certificates: `ζ (2) = π² / 6`, `ζ (3)`, `ζ (5 / 2)`,
  `ζ (2, 1 / 2) = π² / 2`, `ζ (3 / 2, 5 / 2)`, next to the pole, two directions, and binary64.
* The special values, the bounds to nearest even, and the function of E4M3 through binary32 on
  a block of sixteen pairs.
* The bounds that `roundoff` derives, at arguments that are data and at a computed argument.

The kernel evaluates the function at the listed words. A listed certificate makes the word the
real result rounded once, by `zeta_eq_roundReal`.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.Zeta

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics Model

/-- A binary32 word. -/
def single (bits : Nat) : Model FloatFormat.binary32 := Model.ofNatBits bits

/-- A binary64 word. -/
def double (bits : Nat) : Model FloatFormat.binary64 := Model.ofNatBits bits

/-! ## The real function -/

/-- The Hurwitz zeta function is the sum of `(i + q) ^ (-s)` over the naturals, by definition.
For `1 < s` and `0 < q` the series converges to a positive number, the first `N` terms split
off, and at `q = 1` the function is the real part of Mathlib's `riemannZeta`. -/
example (s q : ℝ) (hs : 1 < s) (hq : 0 < q) (N : ℕ) :
    FloatLib.Numerics.zeta s q = ∑' i : ℕ, ((i : ℝ) + q) ^ (-s) ∧
      HasSum (fun i : ℕ => ((i : ℝ) + q) ^ (-s)) (FloatLib.Numerics.zeta s q) ∧
      0 < FloatLib.Numerics.zeta s q ∧
      FloatLib.Numerics.zeta s q = ∑ i ∈ Finset.range N, ((i : ℝ) + q) ^ (-s) +
        FloatLib.Numerics.zeta s (q + N) ∧
      FloatLib.Numerics.zeta s 1 = (riemannZeta (s : ℂ)).re :=
  ⟨rfl, hasSum_zeta hs hq, zeta_pos hs hq, zeta_eq_sum_add hs hq N, zeta_one_eq_riemannZeta hs⟩

/-- For `s + 2 k ≤ c`, `ζ (s, c)` is within `4 / 6 ^ (2 k)` of `c ^ (-s)` times a factor that is
rational at rational arguments, by the Euler–Maclaurin formula. -/
example (s c : ℝ) (hs : 1 < s) (k : ℕ) (hk : k ≠ 0) (hc : s + 2 * (k : ℝ) ≤ c) :
    |FloatLib.Numerics.zeta s c - c ^ (-s) * (c / (s - 1) + 1 / 2 +
        ∑ j ∈ Finset.range (2 * k - 1), (bernoulli (j + 2) : ℝ) / ((j + 2).factorial : ℝ) *
          (∏ i ∈ Finset.range (j + 1), (s + (i : ℝ))) / c ^ (j + 1))| ≤ 4 / 6 ^ (2 * k) :=
  abs_zeta_sub_le hs hk hc

/-- The enclosures of a power `a ^ t` converge at rationals `a > 0` and `t`, and those of
`ζ (s, q)` at rationals `1 < s` and `0 < q`, where enclosure `n` is at most `9 / 2 ^ n` wide. -/
example (a t s q : ℚ) (ha : 0 < a) (hs : 1 < s) (hq : 0 < q) (n : ℕ) :
    RationalInterval.Converges (Enclosure.rpow a t) ((a : ℝ) ^ (t : ℝ)) ∧
      RationalInterval.Converges (Enclosure.zeta s q hq) (FloatLib.Numerics.zeta s q) ∧
      ((Enclosure.zeta s q hq n).hi : ℝ) - ((Enclosure.zeta s q hq n).lo : ℝ) ≤ 9 / 2 ^ n :=
  ⟨Enclosure.converges_rpow ha t, Enclosure.converges_zeta hs hq,
    (Enclosure.zeta_spec hs hq n).2⟩

/-! ## The theorems at named formats -/

/-- In binary64 and in every direction, a certified `zeta` of finite arguments `s > 1` and
`q > 0` is `ζ (u, v)` rounded once, and it meets the contract of one rounding. -/
example (s q : Model FloatFormat.binary64) (u v : ℚ) (hs : toRat? s = some u)
    (hq : toRat? q = some v) (hu : 1 < u) (hv : 0 < v) (mode : IEEERoundingMode)
    (hcertified : zetaCertified s q mode = true) :
    zeta s q mode = roundReal FloatFormat.binary64 mode (FloatLib.Numerics.zeta u v) ∧
      RoundsTo FloatFormat.binary64 mode (FloatLib.Numerics.zeta u v) false (zeta s q mode) :=
  ⟨zeta_eq_roundReal (by decide) hs hq hu hv mode hcertified,
    zeta_roundsTo (by decide) hs hq hu hv mode hcertified⟩

/-- In binary32 and in every direction, `zeta` is finite and within `u |v| + 2 η` of
`v = ζ (s, q)` where `v` is at least half of `limitTolerance` below the largest finite number.
To nearest even every finite result has that bound. -/
example (s q : Model FloatFormat.binary32) (hs : isFinite s = true) (hq : isFinite q = true)
    (hone : 1 < toReal s) (hpos : 0 < toReal q) (mode : IEEERoundingMode)
    (hrange : |FloatLib.Numerics.zeta (toReal s) (toReal q)| +
      (AlgebraicRounding.limitTolerance FloatFormat.binary32 : ℝ) / 2 ≤
        toReal (posMaxFinite FloatFormat.binary32)) :
    (isFinite (zeta s q mode) = true ∧
        MixedError (toReal (zeta s q mode)) (FloatLib.Numerics.zeta (toReal s) (toReal q))
          (unitRoundoffIn FloatFormat.binary32 mode)
          (2 * underflowErrorIn FloatFormat.binary32 mode)) ∧
      (isFinite (zeta s q) = true →
        |toReal (zeta s q) - FloatLib.Numerics.zeta (toReal s) (toReal q)| ≤
          unitRoundoffAt FloatFormat.binary32 *
            |FloatLib.Numerics.zeta (toReal s) (toReal q)| +
              2 * underflowErrorAt FloatFormat.binary32) :=
  ⟨zeta_finite_rounding (by decide) hs hq hone hpos hrange mode,
    abs_toReal_zeta_sub_le s q (by decide) hs hq hone hpos⟩

/-! ## Values -/

/-- `ζ (2) = π² / 6 = 1.6449341`, `ζ (3) = 1.2020569`, `ζ (5 / 2) = 1.3414872` and
`ζ (2, 1 / 2) = π² / 2 = 4.9348022`, each certified. -/
example :
    zetaChecked (single 0x40000000) (single 0x3F800000) = (single 0x3FD28D33, true) ∧
      zetaChecked (single 0x40400000) (single 0x3F800000) = (single 0x3F99DD00, true) ∧
      zetaChecked (single 0x40200000) (single 0x3F800000) = (single 0x3FABB5DB, true) ∧
      zetaChecked (single 0x40000000) (single 0x3F000000) = (single 0x409DE9E6, true) := by
  decide +kernel

/-- `ζ (3 / 2, 5 / 2) = 1.4037797`. Next to the pole, at `s = 1 + 2 ^ -23`, the result is
`2 ^ 23 + 1`. The directions of `ζ (2)`, and binary64 at `ζ (2)` and `ζ (3)`. All are
certified. -/
example :
    zetaChecked (single 0x3FC00000) (single 0x40200000) = (single 0x3FB3AF0E, true) ∧
      zetaChecked (single 0x3F800001) (single 0x3F800000) = (single 0x4B000001, true) ∧
      zetaChecked (single 0x40000000) (single 0x3F800000) .down = (single 0x3FD28D33, true) ∧
      zetaChecked (single 0x40000000) (single 0x3F800000) .up = (single 0x3FD28D34, true) ∧
      zetaChecked (double 0x4000000000000000) (double 0x3FF0000000000000) =
        (double 0x3FFA51A6625307D3, true) ∧
      zetaChecked (double 0x4008000000000000) (double 0x3FF0000000000000) =
        (double 0x3FF33BA004F00621, true) := by
  decide +kernel

/-- Special values: `+∞` at the pole `s = 1` and where `ζ (2, 2 ^ -149)` overflows, the default
NaN at `s < 1`, `q = 0` and `q < 0`, `ζ (s, +∞) = +0`, `ζ (+∞, q)` is `+0`, `1` and `+∞` at
`q = 2`, `1` and `1 / 2`, `ζ (1, +∞) = +∞` and `ζ (+∞, +∞) = +0`, and a NaN operand gives that
NaN quieted. -/
example :
    zeta (single 0x3F800000) (single 0x7F800000) = single 0x7F800000 ∧
      zeta (single 0x7F800000) (single 0x7F800000) = single 0x00000000 ∧
      zeta (single 0xFF800000) (single 0x7F800000) = single 0x7FC00000 ∧
      zeta (single 0x3F800000) (single 0x3F800000) = single 0x7F800000 ∧
      zeta (single 0x40000000) (single 0x00000001) = single 0x7F800000 ∧
      zeta (single 0x3F000000) (single 0x3F800000) = single 0x7FC00000 ∧
      zeta (single 0x40000000) (single 0x00000000) = single 0x7FC00000 ∧
      zeta (single 0x40000000) (single 0xBF800000) = single 0x7FC00000 ∧
      zeta (single 0x40000000) (single 0x7F800000) = single 0x00000000 ∧
      zeta (single 0x7F800000) (single 0x40000000) = single 0x00000000 ∧
      zeta (single 0x7F800000) (single 0x3F800000) = single 0x3F800000 ∧
      zeta (single 0x7F800000) (single 0x3F000000) = single 0x7F800000 ∧
      zeta (single 0x7FA00001) (single 0x3F800000) = single 0x7FE00001 := by
  decide +kernel

/-! ## Through binary32 -/

/-- At the sixteen pairs of the words `0x3C`, `0x40`, `0x44`, `0x48` and `0x30`, `0x38`, `0x40`,
`0x48` of E4M3, the first arguments `3 / 2`, `2`, `3`, `4` and the second arguments `1 / 2`,
`1`, `2`, `4`, the binary32 result of `zeta` passes `throughChecked₂`. -/
theorem zeta_sixteen_pairs :
    [0x3C, 0x40, 0x44, 0x48].all (fun first => [0x30, 0x38, 0x40, 0x48].all fun second =>
      throughChecked₂ FloatFormat.e4m3 FloatFormat.binary32 (fun a b => zetaChecked a b)
        (Model.ofNatBits first) (Model.ofNatBits second)) = true := by
  decide +kernel

/-- In E4M3, `zeta 2 1` computed in binary32 and rounded back is `ζ (2) = π² / 6` rounded once:
the word `1.625`. -/
theorem zeta_two_one_e4m3 :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.zeta ((2 : ℚ) : ℝ) ((1 : ℚ) : ℝ)) false
        (through₂ FloatFormat.e4m3 FloatFormat.binary32 (fun a b => zeta a b)
          (Model.ofNatBits 0x40) (Model.ofNatBits 0x38)) ∧
      through₂ FloatFormat.e4m3 FloatFormat.binary32 (fun a b => zeta a b)
        (Model.ofNatBits 0x40) (Model.ofNatBits 0x38) = Model.ofNatBits 0x3D := by
  have hs : toRat? (Model.ofNatBits 0x40 : Model FloatFormat.e4m3) = some 2 := by
    decide +kernel
  have hq : toRat? (Model.ofNatBits 0x38 : Model FloatFormat.e4m3) = some 1 := by
    decide +kernel
  exact ⟨through_zeta_roundsTo (by decide) (by decide) (by decide) hs hq (by norm_num)
    (by norm_num) (by decide +kernel), by decide +kernel⟩

/-! ## `roundoff` -/

/-- One call of `zeta` with a finite result, in the mixed form. -/
roundoff mixed theorem zeta_mixed :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (s q : Model fmt)
      (hone : 1 < Model.toReal s) (hpos : 0 < Model.toReal q)
      (hout : isFinite (zeta s q) = true) =>
    Model.toReal (zeta s q)

/-- The same call in the absolute analysis. -/
roundoff theorem zeta_bound :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (s q : Model fmt)
      (hone : 1 < Model.toReal s) (hpos : 0 < Model.toReal q)
      (hout : isFinite (zeta s q) = true) =>
    Model.toReal (zeta s q)

/-- `zeta` at a computed second argument: the error of the sum is carried with the slope
`s ζ (s + 1, m)` of `abs_zeta_sub_zeta_right_le`, for the smaller `m` of the computed and the
exact sum. -/
roundoff theorem zeta_of_sum :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (s q r : Model fmt)
      (hone : 1 < Model.toReal s)
      (hcomputed : 0 < Model.toReal (Model.add q r))
      (hexact : 0 < Model.toReal q + Model.toReal r)
      (hout : isFinite (zeta s (Model.add q r)) = true) =>
    Model.toReal (zeta s (Model.add q r))

-- The theorems and the generated bounds rest on the three standard axioms only.
run_cmd do
  for name in [``zeta_mixed, ``zeta_bound, ``zeta_of_sum,
      ``zeta_eq_roundReal, ``zeta_roundsTo, ``zeta_finite_rounding,
      ``zeta_rounding,
      ``abs_toReal_zeta_sub_le, ``Enclosure.converges_zeta, ``Enclosure.zeta_spec,
      ``Enclosure.converges_rpow, ``abs_zeta_sub_le, ``zeta_one_eq_riemannZeta,
      ``through_zeta_roundsTo, ``zeta_sixteen_pairs, ``zeta_two_one_e4m3] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Conformance.BinaryInterchange.Zeta
