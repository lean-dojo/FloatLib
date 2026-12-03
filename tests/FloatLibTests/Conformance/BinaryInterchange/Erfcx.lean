/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.ErfThrough
public import FloatLib.Tactic.Roundoff

/-!
# The scaled complementary error function at named formats

`Model.erfcx` rounds `Numerics.erfcx x = exp (x²) erfc x` once where the result is certified,
for every IEEE descriptor and every finite argument. This module states that at named formats,
evaluates values in Lean's kernel with their certificates, and lets `roundoff` bound programs
that call the function.

* The real function: its definition, the asymptotic expansion with the sign of its remainder,
  and the slope bound.
* The theorems in binary32 and binary64.
* Values in binary32 with their certificates: at small arguments, in the range where the result
  is the product of `exp (x²)` and `erfc x`, at large arguments where it comes from the
  asymptotic expansion, up to the largest finite number, and at negative arguments up to the
  overflow.
* The directions, values in binary64, the special values, the bounds that `roundoff` derives,
  and the function of E4M3 through binary32 at sixteen words.

The kernel evaluates the function at the listed words. A listed certificate makes the word the
real result rounded once, by `erfcx_eq_roundReal`.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.Erfcx

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics Model

/-- A binary32 word. -/
def single (bits : Nat) : Model FloatFormat.binary32 := Model.ofNatBits bits

/-- A binary64 word. -/
def double (bits : Nat) : Model FloatFormat.binary64 := Model.ofNatBits bits

/-! ## The real function -/

/-- The scaled complementary error function is `exp (x²) erfc x`, by definition, with the
derivative `2 x erfcx x - 2 / √π`, and `erfcx (-x) = 2 exp (x²) - erfcx x`. -/
example (x : ℝ) :
    FloatLib.Numerics.erfcx x = Real.exp (x ^ 2) * FloatLib.Numerics.erfc x ∧
      HasDerivAt FloatLib.Numerics.erfcx (2 * x * FloatLib.Numerics.erfcx x - 2 / √Real.pi) x ∧
      FloatLib.Numerics.erfcx (-x) = 2 * Real.exp (x ^ 2) - FloatLib.Numerics.erfcx x :=
  ⟨rfl, hasDerivAt_erfcx x, erfcx_neg x⟩

/-- For `0 < x`, `√π x erfcx x` lies between the sum of an even number of terms
`∏ j < k, -(j + 1 / 2) / x²` of its asymptotic expansion and the sum with one more. With one
term: `x erfcx x ≤ 1 / √π`. -/
example (x : ℝ) (hx : 0 < x) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), ∏ j ∈ Finset.range k, (-((j : ℝ) + 1 / 2) / x ^ 2) ≤
        √Real.pi * x * FloatLib.Numerics.erfcx x ∧
      √Real.pi * x * FloatLib.Numerics.erfcx x ≤
        ∑ k ∈ Finset.range (2 * m + 1), ∏ j ∈ Finset.range k, (-((j : ℝ) + 1 / 2) / x ^ 2) ∧
      x * FloatLib.Numerics.erfcx x ≤ 1 / √Real.pi :=
  ⟨sum_erfcxTerm_le hx m, le_sum_erfcxTerm hx m, mul_erfcx_le hx.le⟩

/-- Between two arguments the function changes by at most `4 m exp (m²) + 2 / √π` times their
distance, where `m` is how far the smaller one is below zero. Between nonnegative arguments
that is `2 / √π`, and there `erfcx x ≤ 1`. -/
example (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∀ u v : ℝ, |FloatLib.Numerics.erfcx u - FloatLib.Numerics.erfcx v| ≤
        (4 * max 0 (-min u v) * Real.exp (max 0 (-min u v) ^ 2) + 2 / √Real.pi) * |u - v|) ∧
      |FloatLib.Numerics.erfcx x - FloatLib.Numerics.erfcx y| ≤ 2 / √Real.pi * |x - y| ∧
      FloatLib.Numerics.erfcx x ≤ 1 := by
  refine ⟨fun u v => abs_erfcx_sub_erfcx_le u v, ?_, erfcx_le_one hx⟩
  have h := abs_erfcx_sub_erfcx_le x y
  have hzero : max 0 (-min x y) = 0 := max_eq_left (by simpa using le_min hx hy)
  rwa [hzero, erfcxSlope_zero] at h

/-- The enclosures behind the function converge to `Numerics.erfcx q` at every rational. -/
example (q : ℚ) :
    RationalInterval.Converges (Enclosure.erfcx q) (FloatLib.Numerics.erfcx q) :=
  Enclosure.converges_erfcx q

/-! ## The theorems at named formats -/

/-- In binary64 and in every direction, a certified `erfcx` of a finite argument is `erfcx` of
its exact value rounded once, and it meets the contract of one rounding with a clear sign bit. -/
example (x : Model FloatFormat.binary64) (q : ℚ) (hq : toRat? x = some q)
    (mode : IEEERoundingMode) (hcertified : erfcxCertified x mode = true) :
    erfcx x mode = roundReal FloatFormat.binary64 mode (FloatLib.Numerics.erfcx q) ∧
      RoundsTo FloatFormat.binary64 mode (FloatLib.Numerics.erfcx q) false (erfcx x mode) :=
  ⟨erfcx_eq_roundReal (by decide) hq mode hcertified,
    erfcx_roundsTo (by decide) hq mode hcertified⟩

/-- The largest finite binary32 number is at least two. -/
theorem two_le_posMaxFinite_binary32 :
    (2 : ℝ) ≤ toReal (posMaxFinite FloatFormat.binary32) := by
  have hq : toRat? (single 0x40000000) = some 2 := by decide +kernel
  have h := abs_toReal_le_posMaxFinite_of_isFinite (single 0x40000000)
    (Algebraic.isFinite_of_toRat?_eq_some hq)
  rw [Algebraic.toReal_of_toRat?_eq_some hq] at h
  simpa using h

/-- In binary32 and in every direction, `erfcx` of a finite nonnegative argument is finite and
within `u |v| + 2 η` of `v = erfcx x`, certified or not. -/
example (x : Model FloatFormat.binary32) (hx : isFinite x = true) (hnonneg : 0 ≤ toReal x)
    (mode : IEEERoundingMode) :
    isFinite (erfcx x mode) = true ∧
      MixedError (toReal (erfcx x mode)) (FloatLib.Numerics.erfcx (toReal x))
        (unitRoundoffIn FloatFormat.binary32 mode)
        (2 * underflowErrorIn FloatFormat.binary32 mode) :=
  erfcx_finite_rounding_of_nonneg (by decide) hx hnonneg two_le_posMaxFinite_binary32 mode

/-! ## Values -/

/-- `erfcx (1 / 2) = 0.61569034`, `erfcx 1 = 0.42758358`, `erfcx 2 = 0.25539568` and
`erfcx 5 = 0.11070464`, each certified. -/
example :
    erfcxChecked (single 0x3F000000) = (single 0x3F1D9DE2, true) ∧
      erfcxChecked (single 0x3F800000) = (single 0x3EDAEC3C, true) ∧
      erfcxChecked (single 0x40000000) = (single 0x3E82C339, true) ∧
      erfcxChecked (single 0x40A00000) = (single 0x3DE2B91D, true) := by
  decide +kernel

/-- At `9` and `10.5` the result is the product of `exp (x²)` and `erfc x`, where `erfc x` is
below `10 ^ -36`, and at `11.5` and `12` it comes from the asymptotic expansion. Each is
certified. -/
example :
    erfcxChecked (single 0x41100000) = (single 0x3D7F3662, true) ∧
      erfcxChecked (single 0x41280000) = (single 0x3D5B1A53, true) ∧
      erfcxChecked (single 0x41380000) = (single 0x3D4832C6, true) ∧
      erfcxChecked (single 0x41400000) = (single 0x3D3FEA36, true) := by
  decide +kernel

/-- `erfcx 100 = 0.0056416138`, `erfcx (10 ^ 10) = 5.6418958e-11`, at the largest finite number
the subnormal `1.6580043e-39`, and at the least positive number `1`, each certified. -/
example :
    erfcxChecked (single 0x42C80000) = (single 0x3BB8DD49, true) ∧
      erfcxChecked (single 0x501502F9) = (single 0x2E78221A, true) ∧
      erfcxChecked (single 0x7F7FFFFF) = (single 0x00120DD7, true) ∧
      erfcxChecked (single 0x00000001) = (single 0x3F800000, true) := by
  decide +kernel

/-- Negative arguments: `erfcx (-1 / 2) = 1.9523605`, `erfcx (-1) = 5.0089801`,
`erfcx (-5) = 1.4400980e11`, `erfcx (-9) = 3.0121946e35`, and the overflow to `+∞` at `-9.5`
and at `-100`, each certified. -/
example :
    erfcxChecked (single 0xBF000000) = (single 0x3FF9E6F3, true) ∧
      erfcxChecked (single 0xBF800000) = (single 0x40A04991, true) ∧
      erfcxChecked (single 0xC0A00000) = (single 0x52061E9D, true) ∧
      erfcxChecked (single 0xC1100000) = (single 0x7A680D11, true) ∧
      erfcxChecked (single 0xC1180000) = (single 0x7F800000, true) ∧
      erfcxChecked (single 0xC2C80000) = (single 0x7F800000, true) := by
  decide +kernel

/-- The directions at `1` and at the least positive number, where the result is just below one,
and binary64 at `1 / 2`, `1`, `10`, `13`, `26`, `10 ^ 300` and `-26`, with the overflow at
`-27`. -/
example :
    erfcxChecked (single 0x3F800000) .down = (single 0x3EDAEC3C, true) ∧
      erfcxChecked (single 0x3F800000) .up = (single 0x3EDAEC3D, true) ∧
      erfcxChecked (single 0x00000001) .down = (single 0x3F7FFFFF, true) ∧
      erfcxChecked (double 0x3FE0000000000000) = (double 0x3FE3B3BC3C98B0F3, true) ∧
      erfcxChecked (double 0x3FF0000000000000) = (double 0x3FDB5D8780F956B2, true) ∧
      erfcxChecked (double 0x4024000000000000) = (double 0x3FACBE831F997124, true) ∧
      erfcxChecked (double 0x402A000000000000) = (double 0x3FA627BCC27CB4AE, true) ∧
      erfcxChecked (double 0x403A000000000000) = (double 0x3F963438BF2C3EE9, true) ∧
      erfcxChecked (double 0x7E37E43C8800759C) = (double 0x01982E6D98711D39, true) ∧
      erfcxChecked (double 0xC03A000000000000) = (double 0x7CF32F288D4422DA, true) ∧
      erfcxChecked (double 0xC03B000000000000) = (double 0x7FF0000000000000, true) := by
  decide +kernel

/-- Special values: `erfcx (±0) = 1`, `erfcx (+∞) = +0`, `erfcx (-∞) = +∞`, and a NaN gives that
NaN quieted. -/
example :
    erfcx (single 0x00000000) = single 0x3F800000 ∧
      erfcx (single 0x80000000) = single 0x3F800000 ∧
      erfcx (single 0x7F800000) = single 0x00000000 ∧
      erfcx (single 0xFF800000) = single 0x7F800000 ∧
      erfcx (single 0x7FA00001) = single 0x7FE00001 := by
  decide +kernel

/-! ## `roundoff` -/

/-- One call of `erfcx` with a finite result, in the mixed form. -/
roundoff mixed theorem erfcx_mixed :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x : Model fmt)
      (hout : isFinite (erfcx x) = true) =>
    Model.toReal (erfcx x)

/-- The same call in the absolute analysis. -/
roundoff theorem erfcx_bound :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x : Model fmt)
      (hout : isFinite (erfcx x) = true) =>
    Model.toReal (erfcx x)

/-- `erfcx` of a computed sum: the error of the sum is propagated with the slope bound
`erfcxSlope`. -/
roundoff theorem erfcx_of_sum :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x y : Model fmt)
      (hout : isFinite (erfcx (Model.add x y)) = true) =>
    Model.toReal (erfcx (Model.add x y))

/-! ## E4M3 through binary32 -/

/-- At the words `0x30` to `0x3F` of E4M3, the arguments from `0.5` to `0.9375`, the binary32
result of `erfcx` passes `throughChecked`. In E4M3 `erfcx (1 / 2) = 0.625`, the word nearest to
`0.6157`, and `erfcx (-1) = 5`, the word nearest to `5.009`. -/
theorem erfcx_sixteen_words :
    (List.range' 0x30 16).all (fun word =>
      throughChecked FloatFormat.e4m3 FloatFormat.binary32 (fun y => erfcxChecked y)
        (Model.ofNatBits word)) = true ∧
      through FloatFormat.e4m3 FloatFormat.binary32 (fun y => erfcx y) (Model.ofNatBits 0x30) =
        Model.ofNatBits 0x32 ∧
      through FloatFormat.e4m3 FloatFormat.binary32 (fun y => erfcx y) (Model.ofNatBits 0xB8) =
        Model.ofNatBits 0x4A := by
  decide +kernel

/-- In E4M3, `erfcx (1 / 2)` computed in binary32 and rounded back is `Numerics.erfcx (1 / 2)`
rounded once. -/
theorem erfcx_half_e4m3 :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.erfcx ((1 / 2 : ℚ) : ℝ)) false
      (through FloatFormat.e4m3 FloatFormat.binary32 (fun y => erfcx y)
        (Model.ofNatBits 0x30)) := by
  have hq : toRat? (Model.ofNatBits 0x30 : Model FloatFormat.e4m3) = some (1 / 2) := by
    decide +kernel
  exact through_erfcx_roundsTo (by decide) (by decide) (by decide) hq (by decide +kernel)

-- The theorems and the generated bounds rest on the three standard axioms only.
run_cmd do
  for name in [``erfcx_eq_roundReal, ``erfcx_roundsTo, ``erfcx_finite_rounding,
      ``erfcx_finite_rounding_of_nonneg, ``erfcx_rounding, ``abs_toReal_erfcx_sub_le,
      ``isFinite_erfcx_of_mixedError, ``FloatLib.Numerics.erfcx_error,
      ``FloatLib.Numerics.MixedError.erfcx, ``Enclosure.converges_erfcx,
      ``Enclosure.contains_erfcxAsymptotic, ``erfcx_asymptotic, ``sum_erfcxTerm_le,
      ``le_sum_erfcxTerm, ``mul_erfcx_le, ``erfcx_le_one, ``abs_erfcx_sub_erfcx_le,
      ``through_erfcx_roundsTo, ``erfcx_mixed, ``erfcx_bound, ``erfcx_of_sum,
      ``erfcx_sixteen_words, ``erfcx_half_e4m3] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Conformance.BinaryInterchange.Erfcx
