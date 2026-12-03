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
# The polygamma functions at named formats

`Model.polygamma n` rounds `Numerics.polygamma n x = ψ⁽ⁿ⁾ x` once where the result is certified,
for every order `n`, every IEEE descriptor and every finite argument that is not zero or a
negative integer. This module states that at named formats, evaluates values in Lean's kernel
with their certificates, and lets `roundoff` bound programs that call the function.

* The real function: the digamma function for `n = 0`, the Hurwitz zeta function at `n + 1` for
  `n ≥ 1`, and Mathlib's Riemann zeta function at the argument one.
* The theorems in binary32 and binary64, and values with their certificates at the orders one,
  two, three and five, at positive and negative arguments, at the least positive and the largest
  finite number, in the directions, and in binary64.
* The special values, the bounds that `roundoff` derives, and the function of E4M3 through
  binary32 at sixteen words.

The kernel evaluates the function at the listed words. A listed certificate makes the word the
real result rounded once, by `polygamma_eq_roundReal`.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.Polygamma

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics Model

/-- A binary32 word. -/
def single (bits : Nat) : Model FloatFormat.binary32 := Model.ofNatBits bits

/-- A binary64 word. -/
def double (bits : Nat) : Model FloatFormat.binary64 := Model.ofNatBits bits

/-! ## The real function -/

/-- `ψ⁽⁰⁾` is the digamma function, the real part of Mathlib's `Complex.digamma`. For `n ≥ 1` and
`0 < x`, `ψ⁽ⁿ⁾ x = (-1) ^ (n + 1) n ! ζ (n + 1, x)`, and at `x = 1` the zeta function is the real
part of Mathlib's `riemannZeta (n + 1)`. -/
example (n : ℕ) (hn : n ≠ 0) (x : ℝ) (hx : 0 < x) :
    FloatLib.Numerics.polygamma 0 x = (Complex.digamma x).re ∧
      FloatLib.Numerics.polygamma n x =
        (-1) ^ (n + 1) * (n.factorial : ℝ) * FloatLib.Numerics.zeta ((n + 1 : ℕ) : ℝ) x ∧
      FloatLib.Numerics.polygamma n 1 =
        (-1) ^ (n + 1) * (n.factorial : ℝ) * (riemannZeta (((n + 1 : ℕ) : ℝ) : ℂ)).re := by
  have hs : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by
    have : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    exact_mod_cast Nat.lt_succ_of_le this
  refine ⟨rfl, polygamma_eq_zeta hn hx, ?_⟩
  rw [polygamma_eq_zeta hn one_pos, zeta_one_eq_riemannZeta hs]

/-- At an argument that is not a pole, `ψ⁽ⁿ⁾ x` for `n ≥ 1` is the sum of the first `m` terms of
its series and the zeta function at the positive argument `x + m`. Between two positive
arguments `ψ⁽ⁿ⁾` changes by at most `(n + 1)! (1 / m ^ (n + 2) + 1 / ((n + 1) m ^ (n + 1)))`
times their distance, for the smaller argument `m` and every `n`. -/
example (n : ℕ) (hn : n ≠ 0) (x : ℝ) (m : ℕ) (hm : 0 < x + (m : ℝ)) (u v : ℝ) (hu : 0 < u)
    (hv : 0 < v) :
    FloatLib.Numerics.polygamma n x = (-1) ^ (n + 1) * (n.factorial : ℝ) *
        (∑ i ∈ Finset.range m, 1 / (x + (i : ℝ)) ^ (n + 1) +
          FloatLib.Numerics.zeta ((n + 1 : ℕ) : ℝ) (x + (m : ℝ))) ∧
      |FloatLib.Numerics.polygamma n u - FloatLib.Numerics.polygamma n v| ≤
        ((n + 1).factorial : ℝ) *
          (1 / min u v ^ (n + 2) + 1 / (((n : ℝ) + 1) * min u v ^ (n + 1))) * |u - v| :=
  ⟨polygamma_eq_sum_add hn hm, abs_polygamma_sub_polygamma_le n hu hv⟩

/-- The enclosures behind the function converge to `Numerics.polygamma n q` for `n ≥ 1` at
every rational. -/
example (n : ℕ) (hn : n ≠ 0) (q : ℚ) :
    RationalInterval.Converges (Enclosure.polygamma n q) (FloatLib.Numerics.polygamma n q) :=
  Enclosure.converges_polygamma hn q

/-! ## The theorems at named formats -/

/-- In binary64, at every order and in every direction, a certified `polygamma` of a finite
argument that is not zero or a negative integer is `Numerics.polygamma n q` rounded once, and it
meets the contract of one rounding. -/
example (n : ℕ) (x : Model FloatFormat.binary64) (q : ℚ) (hq : toRat? x = some q)
    (hpole : ∀ m : ℕ, q ≠ -(m : ℚ)) (mode : IEEERoundingMode)
    (hcertified : polygammaCertified n x mode = true) :
    polygamma n x mode =
        roundReal FloatFormat.binary64 mode (FloatLib.Numerics.polygamma n q) ∧
      RoundsTo FloatFormat.binary64 mode (FloatLib.Numerics.polygamma n q)
        (decide (FloatLib.Numerics.polygamma n q < 0)) (polygamma n x mode) :=
  ⟨polygamma_eq_roundReal n (by decide) hq hpole mode hcertified,
    polygamma_roundsTo n (by decide) hq hpole mode hcertified⟩

/-- In binary32 and in every direction, `polygamma` is finite and within `u |v| + 2 η` of
`v = ψ⁽ⁿ⁾ x` where `v` is at least half of `limitTolerance` below the largest finite number. -/
example (n : ℕ) (x : Model FloatFormat.binary32) (hx : isFinite x = true)
    (hpole : ∀ m : ℕ, toReal x ≠ -(m : ℝ)) (mode : IEEERoundingMode)
    (hrange : |FloatLib.Numerics.polygamma n (toReal x)| +
      (AlgebraicRounding.limitTolerance FloatFormat.binary32 : ℝ) / 2 ≤
        toReal (posMaxFinite FloatFormat.binary32)) :
    isFinite (polygamma n x mode) = true ∧
      MixedError (toReal (polygamma n x mode)) (FloatLib.Numerics.polygamma n (toReal x))
        (unitRoundoffIn FloatFormat.binary32 mode)
        (2 * underflowErrorIn FloatFormat.binary32 mode) :=
  polygamma_finite_rounding n (by decide) hx hpole hrange mode

/-- The order zero is `Model.digamma`. -/
example (x : Model FloatFormat.binary32) (mode : IEEERoundingMode) :
    polygamma 0 x mode = digamma x mode :=
  polygamma_zero x mode

/-! ## Values -/

/-- `ψ' 1 = π² / 6 = 1.6449341`, `ψ' (1 / 2) = π² / 2 = 4.9348022`, `ψ' 100 = 0.010050167` and
`ψ' (-1 / 2) = π² / 2 + 4 = 8.9348022`, each certified. -/
example :
    polygammaChecked 1 (single 0x3F800000) = (single 0x3FD28D33, true) ∧
      polygammaChecked 1 (single 0x3F000000) = (single 0x409DE9E6, true) ∧
      polygammaChecked 1 (single 0x42C80000) = (single 0x3C24A974, true) ∧
      polygammaChecked 1 (single 0xBF000000) = (single 0x410EF4F3, true) := by
  decide +kernel

/-- `ψ'' 1 = -2 ζ (3) = -2.4041138`, `ψ'' (1 / 2) = -14 ζ (3) = -16.828797`,
`ψ'' (-1 / 2) = -0.82879664` and `ψ'' (-5 / 2) = -0.10820405`, each certified. -/
example :
    polygammaChecked 2 (single 0x3F800000) = (single 0xC019DD00, true) ∧
      polygammaChecked 2 (single 0x3F000000) = (single 0xC186A160, true) ∧
      polygammaChecked 2 (single 0xBF000000) = (single 0xBF542C04, true) ∧
      polygammaChecked 2 (single 0xC0200000) = (single 0xBDDD9A16, true) := by
  decide +kernel

/-- `ψ⁽³⁾ 1 = π⁴ / 15 = 6.4939394` and `ψ⁽⁵⁾ (5 / 2) = 0.57856918`, each certified. -/
example :
    polygammaChecked 3 (single 0x3F800000) = (single 0x40CFCE5A, true) ∧
      polygammaChecked 5 (single 0x40200000) = (single 0x3F141D1C, true) := by
  decide +kernel

/-- At the largest finite number `ψ'` is the subnormal `2.9387e-39` and `ψ''` rounds to `-0`.
At the least positive number `ψ'` overflows to `+∞` and `ψ''` to `-∞`. Each is certified. -/
example :
    polygammaChecked 1 (single 0x7F7FFFFF) = (single 0x00200000, true) ∧
      polygammaChecked 2 (single 0x7F7FFFFF) = (single 0x80000000, true) ∧
      polygammaChecked 1 (single 0x00000001) = (single 0x7F800000, true) ∧
      polygammaChecked 2 (single 0x00000001) = (single 0xFF800000, true) := by
  decide +kernel

/-- The directions at `1`, where `ψ''` is negative, and binary64 at `1`, `1 / 2`, `100` and
`-27 / 2`. -/
example :
    polygammaChecked 2 (single 0x3F800000) .down = (single 0xC019DD01, true) ∧
      polygammaChecked 2 (single 0x3F800000) .up = (single 0xC019DD00, true) ∧
      polygammaChecked 1 (single 0x3F800000) .towardZero = (single 0x3FD28D33, true) ∧
      polygammaChecked 1 (double 0x3FF0000000000000) = (double 0x3FFA51A6625307D3, true) ∧
      polygammaChecked 2 (double 0x3FF0000000000000) = (double 0xC0033BA004F00621, true) ∧
      polygammaChecked 1 (double 0x3FE0000000000000) = (double 0x4013BD3CC9BE45DE, true) ∧
      polygammaChecked 3 (double 0x4059000000000000) = (double 0x3EC107D23F73A924, true) ∧
      polygammaChecked 1 (double 0xC02B000000000000) = (double 0x402398AE79CFF28A, true) := by
  decide +kernel

/-- Special values of an odd order: `ψ' (±0) = +∞`, `+∞` at the negative integer `-1`, the
default NaN at `-∞`, `ψ' (+∞) = +0`, and a NaN gives that NaN quieted. -/
example :
    polygamma 1 (single 0x00000000) = single 0x7F800000 ∧
      polygamma 1 (single 0x80000000) = single 0x7F800000 ∧
      polygamma 1 (single 0xBF800000) = single 0x7F800000 ∧
      polygamma 1 (single 0xFF800000) = single 0x7FC00000 ∧
      polygamma 1 (single 0x7F800000) = single 0x00000000 ∧
      polygamma 1 (single 0x7FA00001) = single 0x7FE00001 := by
  decide +kernel

/-- Special values of an even order: `ψ'' (+0) = -∞`, `ψ'' (-0) = +∞`, the default NaN at the
negative integer `-1` and at `-∞`, and `ψ'' (+∞) = -0`. -/
example :
    polygamma 2 (single 0x00000000) = single 0xFF800000 ∧
      polygamma 2 (single 0x80000000) = single 0x7F800000 ∧
      polygamma 2 (single 0xBF800000) = single 0x7FC00000 ∧
      polygamma 2 (single 0xFF800000) = single 0x7FC00000 ∧
      polygamma 2 (single 0x7F800000) = single 0x80000000 := by
  decide +kernel

/-! ## `roundoff` -/

/-- One call of `polygamma` at a positive argument, in the mixed form. -/
roundoff mixed theorem polygamma_mixed :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x : Model fmt)
      (hpos : 0 < Model.toReal x) (hpole : ∀ m : ℕ, Model.toReal x ≠ -(m : ℝ))
      (hout : isFinite (polygamma 1 x) = true) =>
    Model.toReal (polygamma 1 x)

/-- `ψ''` of a computed sum of positive numbers: the error of the sum is propagated with the
slope bound of `abs_polygamma_sub_polygamma_le`. -/
roundoff theorem polygamma_of_sum :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x y : Model fmt)
      (hcomputed : 0 < Model.toReal (Model.add x y))
      (hexact : 0 < Model.toReal x + Model.toReal y)
      (hpole : ∀ m : ℕ, Model.toReal (Model.add x y) ≠ -(m : ℝ))
      (hout : isFinite (polygamma 2 (Model.add x y)) = true) =>
    Model.toReal (polygamma 2 (Model.add x y))

/-! ## E4M3 through binary32 -/

/-- At the words `0x30` to `0x3F` of E4M3, the arguments from `0.5` to `0.9375`, the binary32
results of `ψ'` and `ψ''` pass `throughChecked`. In E4M3 `ψ' (1 / 2) = 5`, the word nearest to
`4.9348`, and `ψ'' (1 / 2) = -16`, the word nearest to `-16.829`. -/
theorem polygamma_sixteen_words :
    (List.range' 0x30 16).all (fun word =>
      throughChecked FloatFormat.e4m3 FloatFormat.binary32 (fun y => polygammaChecked 1 y)
          (Model.ofNatBits word) &&
        throughChecked FloatFormat.e4m3 FloatFormat.binary32 (fun y => polygammaChecked 2 y)
          (Model.ofNatBits word)) = true ∧
      through FloatFormat.e4m3 FloatFormat.binary32 (fun y => polygamma 1 y)
        (Model.ofNatBits 0x30) = Model.ofNatBits 0x4A ∧
      through FloatFormat.e4m3 FloatFormat.binary32 (fun y => polygamma 2 y)
        (Model.ofNatBits 0x30) = Model.ofNatBits 0xD8 := by
  decide +kernel

/-- In E4M3, `ψ' (1 / 2)` computed in binary32 and rounded back is `Numerics.polygamma 1 (1 / 2)`
rounded once. -/
theorem polygamma_half_e4m3 :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.polygamma 1 ((1 / 2 : ℚ) : ℝ))
      (decide (FloatLib.Numerics.polygamma 1 ((1 / 2 : ℚ) : ℝ) < 0))
      (through FloatFormat.e4m3 FloatFormat.binary32 (fun y => polygamma 1 y)
        (Model.ofNatBits 0x30)) := by
  have hq : toRat? (Model.ofNatBits 0x30 : Model FloatFormat.e4m3) = some (1 / 2) := by
    decide +kernel
  have hpole : ∀ m : ℕ, (1 / 2 : ℚ) ≠ -(m : ℚ) := fun m h => by
    linarith [Nat.cast_nonneg (α := ℚ) m]
  exact through_polygamma_roundsTo 1 (by decide) (by decide) (by decide) hq hpole
    (by decide +kernel)

-- The theorems and the generated bounds rest on the three standard axioms only.
run_cmd do
  for name in [``polygamma_eq_roundReal, ``polygamma_roundsTo, ``polygamma_finite_rounding,
      ``polygamma_rounding, ``abs_toReal_polygamma_sub_le, ``isFinite_polygamma_of_mixedError,
      ``FloatLib.Numerics.polygamma_error, ``FloatLib.Numerics.MixedError.polygamma,
      ``Enclosure.converges_polygamma, ``polygamma_eq_zeta, ``polygamma_eq_sum_add,
      ``abs_polygamma_sub_polygamma_le, ``Model.polygamma_zero, ``through_polygamma_roundsTo,
      ``polygamma_mixed, ``polygamma_of_sum, ``polygamma_sixteen_words,
      ``polygamma_half_e4m3] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Conformance.BinaryInterchange.Polygamma
