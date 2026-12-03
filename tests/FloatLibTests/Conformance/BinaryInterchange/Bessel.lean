/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.BesselThrough
public import FloatLib.Tactic.Roundoff

/-!
# The Bessel functions at named formats

`Model.besselJ n` and `Model.besselI n` round `Numerics.besselJ n x`, the real part of Mathlib's
`Complex.besselJ`, and `Numerics.besselI n x` once where the result is certified, for every
natural order, every IEEE descriptor and every finite argument. Both real functions are
hypergeometric series, and their enclosures are instances of the series family. This module
states that at named formats, evaluates values in Lean's kernel with their certificates, and
lets `roundoff` bound programs that call the functions.

* The real functions and the series behind them.
* The theorems in binary32 and binary64.
* Values in binary32 with their certificates: `J_0`, `J_1` and `J_2` at arguments up to `100`,
  `I_0` and `I_1`, the least positive number, where `J_1` rounds to zero and `I_1` to the least
  positive number, and `I_0 100`, which overflows.
* Two directions, values in binary64, the special values, and the bounds that `roundoff`
  derives.
* E4M3 through binary32: sixteen words in the kernel and the statement at one of them, and a
  word of E5M2 where binary32 rounds twice to the wrong word and binary64 does not. The check of
  all the words of the four 8-bit formats is `FloatLibTests.Exhaustive.BesselJThrough` and
  `BesselIThrough` in the exhaustive tier.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.Bessel

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics Model

/-- A binary32 word. -/
def single (bits : Nat) : Model FloatFormat.binary32 := Model.ofNatBits bits

/-- A binary64 word. -/
def double (bits : Nat) : Model FloatFormat.binary64 := Model.ofNatBits bits

/-! ## The real functions -/

/-- `J_n` is the real part of Mathlib's `Complex.besselJ`, by definition, and it is the
hypergeometric series `(x / 2) ^ n / n ! * ₀F₁ (; n + 1; -(x / 2) ^ 2)`. -/
example (n : ℕ) (x : ℝ) :
    FloatLib.Numerics.besselJ n x = (Complex.besselJ n x).re ∧
      FloatLib.Numerics.besselJ n x =
        (x / 2) ^ n / n.factorial * hypergeometric [] [(n : ℚ) + 1] (-(x / 2) ^ 2) :=
  ⟨rfl, besselJ_eq_hypergeometric n x⟩

/-- `I_n` is the same series at `(x / 2) ^ 2`, by definition. -/
example (n : ℕ) (x : ℝ) :
    FloatLib.Numerics.besselI n x =
      (x / 2) ^ n / n.factorial * hypergeometric [] [(n : ℚ) + 1] ((x / 2) ^ 2) := rfl

/-- The hypergeometric series with at most as many upper parameters as lower ones sums to the
hypergeometric function, which is defined from Mathlib's `Complex.regularizedHGFun`, at every
rational argument. -/
example (a b : List ℚ) (hcard : a.length ≤ b.length) (hb : ∀ q ∈ b, ∀ n : ℕ, q ≠ -(n : ℚ))
    (z : ℚ) :
    HasSum (fun k => ((∏ j ∈ Finset.range k, hypergeometricRatio a b z j : ℚ) : ℝ))
      (hypergeometric a b z) :=
  hasSum_hypergeometric hcard hb z

/-- The enclosures of every series with rational term ratios that decay converge to its sum,
and so do those of the two Bessel functions at every rational argument. -/
example (s : Enclosure.RatioSeries) (F : ℝ) (h : HasSum (fun k => (s.term k : ℝ)) F) (n : ℕ)
    (x : ℚ) :
    RationalInterval.Converges s.enclosure F ∧
      RationalInterval.Converges (Enclosure.besselJ n x) (FloatLib.Numerics.besselJ n x) ∧
      RationalInterval.Converges (Enclosure.besselI n x) (FloatLib.Numerics.besselI n x) :=
  ⟨s.converges_enclosure h, Enclosure.converges_besselJ n x, Enclosure.converges_besselI n x⟩

/-- A series whose ratios are at most `c / (k + 1)` in magnitude, as that of an entire function,
is a `RatioSeries` from the index `⌈2 c⌉` on, with the ratios it was given. -/
example (ratio : ℕ → ℚ) (c : ℚ) (h : ∀ k, |ratio k| ≤ c / ((k : ℚ) + 1)) :
    (Enclosure.RatioSeries.ofFactorialDecay ratio c h).start = ⌈2 * c⌉₊ ∧
      (Enclosure.RatioSeries.ofFactorialDecay ratio c h).ratio = ratio :=
  ⟨rfl, rfl⟩

/-- Both functions change between two reals by at most `besselSlope` times their distance. -/
example (n : ℕ) (u v : ℝ) :
    |FloatLib.Numerics.besselJ n u - FloatLib.Numerics.besselJ n v| ≤
        besselSlope n (max |u| |v|) * |u - v| ∧
      |FloatLib.Numerics.besselI n u - FloatLib.Numerics.besselI n v| ≤
        besselSlope n (max |u| |v|) * |u - v| :=
  ⟨abs_besselJ_sub_besselJ_le n u v, abs_besselI_sub_besselI_le n u v⟩

/-! ## The theorems at named formats -/

/-- In binary64 and in every direction, a certified `J_n` of a finite nonzero argument is
`Numerics.besselJ n q` rounded once, and it meets the contract of one rounding. -/
example (n : ℕ) (x : Model FloatFormat.binary64) (q : ℚ) (hq : toRat? x = some q) (hne : q ≠ 0)
    (mode : IEEERoundingMode) (hcertified : besselJCertified n x mode = true) :
    besselJ n x mode = roundReal FloatFormat.binary64 mode (FloatLib.Numerics.besselJ n q) ∧
      RoundsTo FloatFormat.binary64 mode (FloatLib.Numerics.besselJ n q)
        (decide (FloatLib.Numerics.besselJ n q < 0)) (besselJ n x mode) :=
  ⟨besselJ_eq_roundReal (by decide) n hq hne mode hcertified,
    besselJ_roundsTo (by decide) n hq hne mode hcertified⟩

/-- The same for `I_n` in binary32, whose sign is that of `q ^ n`. -/
example (n : ℕ) (x : Model FloatFormat.binary32) (q : ℚ) (hq : toRat? x = some q) (hne : q ≠ 0)
    (mode : IEEERoundingMode) (hcertified : besselICertified n x mode = true) :
    besselI n x mode = roundReal FloatFormat.binary32 mode (FloatLib.Numerics.besselI n q) ∧
      RoundsTo FloatFormat.binary32 mode (FloatLib.Numerics.besselI n q)
        (decide (q < 0) && decide (n % 2 = 1)) (besselI n x mode) :=
  ⟨besselI_eq_roundReal (by decide) n hq hne mode hcertified,
    besselI_roundsTo (by decide) n hq hne mode hcertified⟩

/-- In binary32 and in every direction, `J_n` and `I_n` are finite and within `u |v| + 2 η` of
the real result `v` where `v` is at least half of `limitTolerance` below the largest finite
number in magnitude. -/
example (n : ℕ) (x : Model FloatFormat.binary32) (hx : isFinite x = true)
    (mode : IEEERoundingMode)
    (hJ : |FloatLib.Numerics.besselJ n (toReal x)| +
      (AlgebraicRounding.limitTolerance FloatFormat.binary32 : ℝ) / 2 ≤
        toReal (posMaxFinite FloatFormat.binary32))
    (hI : |FloatLib.Numerics.besselI n (toReal x)| +
      (AlgebraicRounding.limitTolerance FloatFormat.binary32 : ℝ) / 2 ≤
        toReal (posMaxFinite FloatFormat.binary32)) :
    (isFinite (besselJ n x mode) = true ∧
        MixedError (toReal (besselJ n x mode)) (FloatLib.Numerics.besselJ n (toReal x))
          (unitRoundoffIn FloatFormat.binary32 mode)
          (2 * underflowErrorIn FloatFormat.binary32 mode)) ∧
      (isFinite (besselI n x mode) = true ∧
        MixedError (toReal (besselI n x mode)) (FloatLib.Numerics.besselI n (toReal x))
          (unitRoundoffIn FloatFormat.binary32 mode)
          (2 * underflowErrorIn FloatFormat.binary32 mode)) :=
  ⟨besselJ_finite_rounding (by decide) n hx hJ mode,
    besselI_finite_rounding (by decide) n hx hI mode⟩

/-! ## Values in the kernel -/

/-- `J_0 1 = 0.76519769`, `J_1 1 = 0.44005059`, `J_0 2.5 = -0.048383776` and
`J_2 10 = 0.25463031`, each certified. -/
example :
    besselJChecked 0 (single 0x3F800000) = (single 0x3F43E3FF, true) ∧
      besselJChecked 1 (single 0x3F800000) = (single 0x3EE14E4F, true) ∧
      besselJChecked 0 (single 0x40200000) = (single 0xBD462E11, true) ∧
      besselJChecked 2 (single 0x41200000) = (single 0x3E825EE8, true) := by
  decide +kernel

/-- `J_0 100 = 0.019985850`, where the terms of the series reach `10 ^ 41`, and
`J_1 (-0.5) = -0.24226846`, certified. -/
example :
    besselJChecked 0 (single 0x42C80000) = (single 0x3CA3B95E, true) ∧
      besselJChecked 1 (single 0xBF000000) = (single 0xBE781539, true) := by
  decide +kernel

/-- `I_0 1 = 1.2660659`, `I_1 1 = 0.56515910`, `I_1 (-3) = -3.9533702` and
`I_0 88 = 7.0339e36`, certified. -/
example :
    besselIChecked 0 (single 0x3F800000) = (single 0x3FA20E72, true) ∧
      besselIChecked 1 (single 0x3F800000) = (single 0x3F10AE44, true) ∧
      besselIChecked 1 (single 0xC0400000) = (single 0xC07D0405, true) ∧
      besselIChecked 0 (single 0x42B00000) = (single 0x7CA9567E, true) := by
  decide +kernel

/-- At the least positive number `x`, the results `J_1 x` and `I_1 x` are just below and just
above `x / 2`, half the least positive number: `J_1` rounds to zero and `I_1` to `x`, both
certified. `I_0 100` overflows to `+∞`, certified. -/
example :
    besselJChecked 1 (single 0x00000001) = (single 0x00000000, true) ∧
      besselIChecked 1 (single 0x00000001) = (single 0x00000001, true) ∧
      besselIChecked 0 (single 0x42C80000) = (single 0x7F800000, true) := by
  decide +kernel

/-- The directions: `J_0 1` downward and upward are neighbours. -/
example :
    besselJChecked 0 (single 0x3F800000) .down = (single 0x3F43E3FE, true) ∧
      besselJChecked 0 (single 0x3F800000) .up = (single 0x3F43E3FF, true) := by
  decide +kernel

/-- Binary64: `J_0 1`, `J_1 2.5` and `I_0 1`, certified. -/
example :
    besselJChecked 0 (double 0x3FF0000000000000) = (double 0x3FE87C7FDBD7B8F0, true) ∧
      besselJChecked 1 (double 0x4004000000000000) = (double 0x3FDFD063C84795FF, true) ∧
      besselIChecked 0 (double 0x3FF0000000000000) = (double 0x3FF441CE4B386C2D, true) := by
  decide +kernel

/-! ## Special values -/

/-- At a zero: `J_0 = I_0 = 1`, and for the order one a zero with the sign of the argument, for
the order two a positive zero. -/
example :
    besselJ 0 (single 0x00000000) = single 0x3F800000 ∧
      besselI 0 (single 0x80000000) = single 0x3F800000 ∧
      besselJ 1 (single 0x80000000) = single 0x80000000 ∧
      besselI 1 (single 0x80000000) = single 0x80000000 ∧
      besselJ 2 (single 0x80000000) = single 0x00000000 := by
  decide +kernel

/-- At an infinity `J_n` is a zero and `I_n` an infinity, negative at `-∞` for an odd order. A
NaN gives that NaN quieted. -/
example :
    besselJ 0 (single 0x7F800000) = single 0x00000000 ∧
      besselJ 1 (single 0xFF800000) = single 0x80000000 ∧
      besselI 0 (single 0xFF800000) = single 0x7F800000 ∧
      besselI 1 (single 0xFF800000) = single 0xFF800000 ∧
      besselJ 0 (single 0x7FA00001) = single 0x7FE00001 := by
  decide +kernel

/-! ## `roundoff` -/

/-- One call of `J_0` with a finite result, in the mixed form: the unit roundoff of the format
times `|J_0 x|`, plus twice the underflow allowance. -/
roundoff mixed theorem besselJ_mixed :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x : Model fmt)
      (hout : isFinite (besselJ 0 x) = true) =>
    Model.toReal (besselJ 0 x)

/-- One call of `I_1` in the absolute analysis. -/
roundoff theorem besselI_bound :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x : Model fmt)
      (hout : isFinite (besselI 1 x) = true) =>
    Model.toReal (besselI 1 x)

/-- `J_1` of a computed sum: the error of the sum is propagated through the real function with
the slope bound `besselSlope`. -/
roundoff theorem besselJ_of_sum :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x y : Model fmt)
      (hout : isFinite (besselJ 1 (Model.add x y)) = true) =>
    Model.toReal (besselJ 1 (Model.add x y))

/-! ## E4M3 through binary32 -/

/-- At the words `0x38` to `0x47` of E4M3, the arguments from `1` to `1.875`, the binary32
results of `J_0`, `J_1`, `I_0` and `I_1` pass `throughChecked`: they are certified and finite,
and they pass the single-rounding check. -/
theorem bessel_sixteen_words :
    (List.range' 0x38 16).all (fun word =>
      throughChecked FloatFormat.e4m3 FloatFormat.binary32 (fun y => besselJChecked 0 y)
          (Model.ofNatBits word) &&
        throughChecked FloatFormat.e4m3 FloatFormat.binary32 (fun y => besselJChecked 1 y)
          (Model.ofNatBits word) &&
        throughChecked FloatFormat.e4m3 FloatFormat.binary32 (fun y => besselIChecked 0 y)
          (Model.ofNatBits word) &&
        throughChecked FloatFormat.e4m3 FloatFormat.binary32 (fun y => besselIChecked 1 y)
          (Model.ofNatBits word)) = true := by
  decide +kernel

/-- In E4M3, `J_0 1` computed in binary32 and rounded back is `Numerics.besselJ 0 1` rounded
once. -/
theorem besselJ_one_e4m3 :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.besselJ 0 ((1 : ℚ) : ℝ))
      (decide (FloatLib.Numerics.besselJ 0 ((1 : ℚ) : ℝ) < 0))
      (through FloatFormat.e4m3 FloatFormat.binary32 (fun y => besselJ 0 y)
        (Model.ofNatBits 0x38)) := by
  have hq : toRat? (Model.ofNatBits 0x38 : Model FloatFormat.e4m3) = some 1 := by decide +kernel
  exact through_besselJ_roundsTo (by decide) (by decide) (by decide) 0 hq one_ne_zero
    (by decide +kernel)

/-- In E4M3: `J_0 1 = 0.75`, `J_1 1 = 0.4375`, `I_0 1 = 1.25` and `I_1 1 = 0.5625`, the words
nearest to `0.7652`, `0.4401`, `1.2661` and `0.5652`. -/
example :
    through FloatFormat.e4m3 FloatFormat.binary32 (fun y => besselJ 0 y) (Model.ofNatBits 0x38) =
        Model.ofNatBits 0x34 ∧
      through FloatFormat.e4m3 FloatFormat.binary32 (fun y => besselJ 1 y)
        (Model.ofNatBits 0x38) = Model.ofNatBits 0x2E ∧
      through FloatFormat.e4m3 FloatFormat.binary32 (fun y => besselI 0 y)
        (Model.ofNatBits 0x38) = Model.ofNatBits 0x3A ∧
      through FloatFormat.e4m3 FloatFormat.binary32 (fun y => besselI 1 y)
        (Model.ofNatBits 0x38) = Model.ofNatBits 0x31 := by
  decide +kernel

/-- A word that neither list of a function holds passes the check at one argument. -/
example {narrow wide : FloatFormat} {f : Model wide → Model wide × Bool} {x : Model narrow}
    (hfinite : x.toNatBits ∉ throughNonfinite narrow wide f)
    (hx : x.toNatBits ∉ throughCheckedFailures narrow wide f) :
    throughChecked narrow wide f x = true :=
  throughChecked_of_not_mem hfinite hx

/-- Why E5M2 takes `J_1` from binary64. At the word `3`, the argument `3 * 2 ^ -16`, `J_1 x` is
just below `x / 2`, halfway between the words `1` and `2`. Its binary32 rounding is `x / 2`
itself, and from there the tie goes to the even word `2`. Through binary64 the result is the
word `1`, which is `J_1 x` rounded once. -/
example :
    through FloatFormat.e5m2 FloatFormat.binary32 (fun y => besselJ 1 y) (Model.ofNatBits 3) =
        Model.ofNatBits 2 ∧
      through FloatFormat.e5m2 FloatFormat.binary64 (fun y => besselJ 1 y) (Model.ofNatBits 3) =
        Model.ofNatBits 1 ∧
      throughChecked FloatFormat.e5m2 FloatFormat.binary32 (fun y => besselJChecked 1 y)
        (Model.ofNatBits 3) = false ∧
      throughChecked FloatFormat.e5m2 FloatFormat.binary64 (fun y => besselJChecked 1 y)
        (Model.ofNatBits 3) = true := by
  decide +kernel

-- The theorems and the generated bounds rest on the three standard axioms only.
run_cmd do
  for name in [``besselJ_eq_roundReal, ``besselJ_roundsTo, ``besselJ_finite_rounding,
      ``besselJ_rounding, ``abs_toReal_besselJ_sub_le, ``isFinite_besselJ_of_mixedError,
      ``besselI_eq_roundReal, ``besselI_roundsTo, ``besselI_finite_rounding, ``besselI_rounding,
      ``abs_toReal_besselI_sub_le, ``isFinite_besselI_of_mixedError,
      ``FloatLib.Numerics.besselJ_error, ``FloatLib.Numerics.besselI_error,
      ``FloatLib.Numerics.MixedError.besselJ, ``FloatLib.Numerics.MixedError.besselI,
      ``Enclosure.converges_besselJ, ``Enclosure.converges_besselI,
      ``Enclosure.RatioSeries.converges_enclosure, ``hasSum_hypergeometric,
      ``through_besselJ_roundsTo, ``through_besselI_roundsTo, ``besselJ_mixed, ``besselI_bound,
      ``besselJ_of_sum, ``bessel_sixteen_words, ``besselJ_one_e4m3] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Conformance.BinaryInterchange.Bessel
