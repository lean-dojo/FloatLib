/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Erf
public import FloatLib.Tactic.Roundoff

/-!
# The error function and its complement at named formats

`Model.erf` and `Model.erfc` round `Numerics.erf` and `Numerics.erfc` once where the result is
certified, and within `u |v| + 2 η` of the real value `v` everywhere, for every IEEE descriptor.
This module states that at named formats, evaluates values in Lean's kernel with their
certificates, and lets `roundoff` bound programs that call the two functions.

* The real functions: `Numerics.erf x` is `2 / √π ∫₀ˣ exp (-t²) dt` by definition.
* The theorems in binary32 and binary64: a certified result is the real result rounded once, and
  every result of a finite argument is finite and accurate.
* Values in binary32 with their certificates: `erf` at `1`, `1 / 2`, `-2`, `3`, a tiny argument
  and the least positive number; `erf 4`, which rounds to one to nearest and to the number below
  one downward, both certified; `erfc` at `1`, `-3`, `5`, and at `10` and `11`, where the result
  is in the subnormal range and below it.
* A result without a certificate: `erf 100` rounded downward. The enclosure `[1 - 2 ^ -n, 1]`
  never decides between one and the number below it, and the result is still the right word.
* Values in binary64, special values, and the bounds that `roundoff` derives.

The kernel evaluates the two functions at the listed words. A listed certificate makes the word
the real result rounded once, by `erf_eq_roundReal` and `erfc_eq_roundReal`.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.Erf

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics Model

/-- A binary32 word. -/
def single (bits : Nat) : Model FloatFormat.binary32 := Model.ofNatBits bits

/-- A binary64 word. -/
def double (bits : Nat) : Model FloatFormat.binary64 := Model.ofNatBits bits

/-! ## The real functions -/

/-- The error function is the Gaussian integral with its normalization, by definition. -/
example (x : ℝ) :
    FloatLib.Numerics.erf x = 2 / √Real.pi * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) := rfl

/-- The complementary error function is one minus the error function, by definition. -/
example (x : ℝ) : FloatLib.Numerics.erfc x = 1 - FloatLib.Numerics.erf x := rfl

/-! ## The theorems at named formats -/

/-- In binary64 and in every direction, a certified `erf` of a finite argument is `erf` of its
exact value rounded once. -/
example (x : Model FloatFormat.binary64) (q : ℚ) (hq : toRat? x = some q)
    (mode : IEEERoundingMode) (hcertified : erfCertified x mode = true) :
    erf x mode = roundReal FloatFormat.binary64 mode (FloatLib.Numerics.erf q) (signBit x) :=
  erf_eq_roundReal (by decide) hq mode hcertified

/-- The same as the contract of one rounding, at a nonzero argument. -/
example (x : Model FloatFormat.binary32) (q : ℚ) (hq : toRat? x = some q) (hne : q ≠ 0)
    (mode : IEEERoundingMode) (hcertified : erfCertified x mode = true) :
    RoundsTo FloatFormat.binary32 mode (FloatLib.Numerics.erf q) (decide (q < 0)) (erf x mode) :=
  erf_roundsTo (by decide) hq hne mode hcertified

/-- In binary32 and in every direction, `erf` of a finite argument is finite and within
`u |erf x| + 2 η` of `erf x`, with or without a certificate. -/
example (x : Model FloatFormat.binary32) (hx : isFinite x = true) (mode : IEEERoundingMode) :
    isFinite (erf x mode) = true ∧
      MixedError (toReal (erf x mode)) (FloatLib.Numerics.erf (toReal x))
        (unitRoundoffIn FloatFormat.binary32 mode)
        (2 * underflowErrorIn FloatFormat.binary32 mode) :=
  erf_finite_rounding (by decide) hx mode

/-- In binary64 and in every direction, a certified `erfc` of a finite argument is `erfc` of its
exact value rounded once, and it meets the contract of one rounding with a clear sign bit. -/
example (x : Model FloatFormat.binary64) (q : ℚ) (hq : toRat? x = some q)
    (mode : IEEERoundingMode) (hcertified : erfcCertified x mode = true) :
    erfc x mode = roundReal FloatFormat.binary64 mode (FloatLib.Numerics.erfc q) ∧
      RoundsTo FloatFormat.binary64 mode (FloatLib.Numerics.erfc q) false (erfc x mode) :=
  ⟨erfc_eq_roundReal (by decide) hq mode hcertified,
    erfc_roundsTo (by decide) hq mode hcertified⟩

/-- Every result of `erf` in binary64, certified or not, is the rounding of a real within half
of `limitTolerance`, `2 ^ -1140`, of `erf q`. -/
example (x : Model FloatFormat.binary64) (q : ℚ) (hq : toRat? x = some q)
    (mode : IEEERoundingMode) :
    ∃ m : ℝ, |m - FloatLib.Numerics.erf q| ≤
        (AlgebraicRounding.limitTolerance FloatFormat.binary64 : ℝ) / 2 ∧
      erf x mode = roundReal FloatFormat.binary64 mode m
        (erfRule (.finite (signBit x) q)).zeroSign := by
  have h := LimitRounding.Rule.exists_deliver_eq_roundReal (fmt := FloatFormat.binary64)
    (by decide) mode (erfRule_denotes (signBit x) q)
  rwa [← LimitRounding.unary_of_toRat? erfRule hq mode] at h

/-- A finite `erfc` to nearest even is within `u |erfc x| + 2 η` of `erfc x` in every IEEE
format, also in one that does not hold two, where a result may overflow. -/
example (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x : Model fmt) (q : ℚ)
    (hq : toRat? x = some q) (hfinite : isFinite (erfc x) = true) :
    MixedError (toReal (erfc x)) (FloatLib.Numerics.erfc q) (unitRoundoffIn fmt .nearest)
      (2 * underflowErrorIn fmt .nearest) :=
  LimitRounding.unary_rounding hfmt (Or.inl rfl) hq (erfcRule_denotes (signBit x) q) hfinite

/-- The complementary error function stays between zero and two. -/
example (x : ℝ) : 0 < FloatLib.Numerics.erfc x ∧ FloatLib.Numerics.erfc x < 2 :=
  ⟨erfc_pos x, erfc_lt_two x⟩

/-- Binary32 holds two: the word `0x40000000` is two. -/
theorem two_le_posMaxFinite_binary32 :
    (2 : ℝ) ≤ toReal (posMaxFinite FloatFormat.binary32) := by
  have hq : toRat? (single 0x40000000) = some 2 := by decide +kernel
  have h := abs_toReal_le_posMaxFinite_of_isFinite (single 0x40000000)
    (Algebraic.isFinite_of_toRat?_eq_some hq)
  rw [Algebraic.toReal_of_toRat?_eq_some hq] at h
  simpa using h

/-- In binary32 and in every direction, `erfc` of a finite argument is finite and within
`u |erfc x| + 2 η` of `erfc x`, with or without a certificate. -/
example (x : Model FloatFormat.binary32) (hx : isFinite x = true) (mode : IEEERoundingMode) :
    isFinite (erfc x mode) = true ∧
      MixedError (toReal (erfc x mode)) (FloatLib.Numerics.erfc (toReal x))
        (unitRoundoffIn FloatFormat.binary32 mode)
        (2 * underflowErrorIn FloatFormat.binary32 mode) :=
  erfc_finite_rounding (by decide) hx two_le_posMaxFinite_binary32 mode

/-! ## Values in the kernel -/

/-- `erf 1 = 0.84270078`, `erf (1 / 2) = 0.52049989`, `erf (-2) = -0.99532229` and
`erf 3 = 0.99997789` in binary32, each certified. -/
example :
    erfChecked (single 0x3F800000) = (single 0x3F57BB3D, true) ∧
      erfChecked (single 0x3F000000) = (single 0x3F053F7B, true) ∧
      erfChecked (single 0xC0000000) = (single 0xBF7ECD71, true) ∧
      erfChecked (single 0x40400000) = (single 0x3F7FFE8D, true) := by
  decide +kernel

/-- A tiny argument and the least positive number: `erf x` is next to `2 x / √π`, and the least
positive number rounds to itself. Both are certified. -/
example :
    erfChecked (single 0x1E3CE508) = (single 0x1E552511, true) ∧
      erfChecked (single 0x00000001) = (single 0x00000001, true) := by
  decide +kernel

/-- `erf 4 = 1 - 1.5e-8` in binary32: one to nearest and upward, the number below one downward,
and `erf (-4)` upward is the number above minus one. Each is certified. -/
example :
    erfChecked (single 0x40800000) = (single 0x3F800000, true) ∧
      erfChecked (single 0x40800000) .down = (single 0x3F7FFFFF, true) ∧
      erfChecked (single 0x40800000) .up = (single 0x3F800000, true) ∧
      erfChecked (single 0xC0800000) .up = (single 0xBF7FFFFF, true) := by
  decide +kernel

/-- `erf 100` in binary32: one to nearest, certified. Downward the result is the number below
one, without a certificate: no enclosure `[1 - 2 ^ -n, 1]` decides that rounding. -/
example :
    erfChecked (single 0x42C80000) = (single 0x3F800000, true) ∧
      erfChecked (single 0x42C80000) .down = (single 0x3F7FFFFF, false) := by
  decide +kernel

/-- `erfc 1 = 0.15729921`, `erfc (-3) = 1.9999779` and `erfc 5 = 1.5374597e-12` in binary32,
each certified. -/
example :
    erfcChecked (single 0x3F800000) = (single 0x3E21130B, true) ∧
      erfcChecked (single 0xC0400000) = (single 0x3FFFFF47, true) ∧
      erfcChecked (single 0x40A00000) = (single 0x2BD860D4, true) := by
  decide +kernel

/-- The subnormal range and below it. `erfc 10 = 2.09e-45` is the least positive number to
nearest and twice that upward. `erfc 11 = 1.44e-54` is a positive zero to nearest and the least
positive number upward. Each is certified: the result is known to be positive, so no positive
lower bound has to be computed. -/
example :
    erfcChecked (single 0x41200000) = (single 0x00000001, true) ∧
      erfcChecked (single 0x41200000) .up = (single 0x00000002, true) ∧
      erfcChecked (single 0x41300000) = (single 0x00000000, true) ∧
      erfcChecked (single 0x41300000) .up = (single 0x00000001, true) := by
  decide +kernel

/-- `erfc 1e30` in binary32, far below the least positive number: a positive zero to nearest and
the least positive number upward, both certified. -/
example :
    erfcChecked (single 0x7149F2CA) = (single 0x00000000, true) ∧
      erfcChecked (single 0x7149F2CA) .up = (single 0x00000001, true) := by
  decide +kernel

/-- `erf 1 = 0.8427007929497149` and `erfc 1 = 0.15729920705028513` in binary64, certified. -/
example :
    erfChecked (double 0x3FF0000000000000) = (double 0x3FEAF767A741088B, true) ∧
      erfcChecked (double 0x3FF0000000000000) = (double 0x3FC4226162FBDDD5, true) := by
  decide +kernel

/-! ## Special values -/

/-- `erf (±0) = ±0`, `erf (±∞) = ±1`, and a signaling NaN gives that NaN quieted. -/
example :
    erf (single 0x00000000) = single 0x00000000 ∧ erf (single 0x80000000) = single 0x80000000 ∧
      erf (single 0x7F800000) = single 0x3F800000 ∧
      erf (single 0xFF800000) = single 0xBF800000 ∧
      erf (single 0x7FA00001) = single 0x7FE00001 := by
  decide +kernel

/-- `erfc 0 = 1`, `erfc (+∞) = +0`, `erfc (-∞) = 2`, and a signaling NaN gives that NaN
quieted. -/
example :
    erfc (single 0x00000000) = single 0x3F800000 ∧ erfc (single 0x80000000) = single 0x3F800000 ∧
      erfc (single 0x7F800000) = single 0x00000000 ∧
      erfc (single 0xFF800000) = single 0x40000000 ∧
      erfc (single 0x7FA00001) = single 0x7FE00001 := by
  decide +kernel

/-! ## `roundoff` -/

/-- One call of `erf`, in the mixed form: the unit roundoff of the format times `|erf x|`, plus
twice the underflow allowance, with the finiteness of the argument as the only condition. -/
roundoff mixed theorem erf_mixed :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x : Model fmt) =>
    Model.toReal (erf x)

example (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x : Model fmt) :=
  show isFinite x = true → MixedError (toReal (erf x)) (FloatLib.Numerics.erf (toReal x))
    (unitRoundoffAt fmt) (2 * underflowErrorAt fmt) from erf_mixed fmt hfmt x

/-- The same call in the absolute analysis. -/
roundoff theorem erf_bound :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x : Model fmt) =>
    Model.toReal (erf x)

/-- `erf` of a computed product: the error of the product is propagated through the real
function with its Lipschitz constant `2 / √π`. -/
roundoff mixed theorem erf_of_product :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x y : Model fmt) =>
    Model.toReal (erf (Model.mul x y))

/-- A sum of two calls. -/
roundoff theorem erf_sum :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x y : Model fmt) =>
    Model.toReal (Model.add (erf x) (erf y))

/-- `erfc` of a computed difference, in a format that holds two. -/
roundoff mixed theorem erfc_of_difference :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
      (hrange : 2 ≤ toReal (posMaxFinite fmt)) (x y : Model fmt) =>
    Model.toReal (erfc (Model.sub x y))

-- The theorems and the generated bounds rest on the three standard axioms only.
run_cmd do
  for name in [``erf_eq_roundReal, ``erf_roundsTo, ``erf_finite_rounding, ``erf_rounding,
      ``abs_toReal_erf_sub_le, ``isFinite_erf, ``erfc_eq_roundReal, ``erfc_roundsTo,
      ``erfc_finite_rounding, ``erfc_rounding, ``abs_toReal_erfc_sub_le, ``isFinite_erfc,
      ``FloatLib.Numerics.erf_error, ``FloatLib.Numerics.erfc_error,
      ``FloatLib.Numerics.MixedError.erf, ``FloatLib.Numerics.MixedError.erfc,
      ``Enclosure.converges_erf, ``Enclosure.converges_erfc,
      ``AlgebraicRounding.roundReal_eq_of_roundLimit,
      ``AlgebraicRounding.exists_roundReal_eq_roundLimit, ``erf_mixed, ``erf_bound,
      ``erf_of_product, ``erf_sum, ``erfc_of_difference] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Conformance.BinaryInterchange.Erf
