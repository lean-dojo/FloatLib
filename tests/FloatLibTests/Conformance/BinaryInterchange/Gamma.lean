/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Gamma
public import FloatLib.Tactic.Roundoff

/-!
# The logarithm of the gamma function and the digamma function at named formats

`Model.lgamma` rounds `Numerics.lgamma x = log |Γ x|`, Mathlib's `Real.log (Real.Gamma x)`,
once where the result is certified, for every IEEE descriptor and every finite argument that is
not zero or a negative integer. This module states that at named formats, evaluates values in
Lean's kernel with their certificates, and lets `roundoff` bound programs that call the
function.

* The theorems in binary32 and binary64: a certified result is the real result rounded once, and
  a finite result to nearest is within `u |v| + 2 η` of it.
* Values in binary32 with their certificates: at `1 / 2`, where the result is `log √π`, at
  `3 / 2`, `3`, `-1 / 2`, `-5 / 2` and `100`, at the least positive number, and at the
  neighbours of the zeros `1` and `2`, where the result is near `10 ^ -7`.
* The four directions at `1 / 2` and `3 / 2`, values in binary64, the special values, and the
  bounds that `roundoff` derives.

The kernel evaluates the function at the listed words. A listed certificate makes the word the
real result rounded once, by `lgamma_eq_roundReal`.

`Model.digamma` rounds `Numerics.digamma x`, the real part of Mathlib's `Complex.digamma`, in
the same way. Its enclosures come from the Euler–Maclaurin formula, which needs no step of the
recurrence at a large positive argument. The second half of the module has its theorems, values
at `1`, `1 / 2`, `100`, `-1 / 2`, next to its positive zero, at the least positive and the
largest finite number, the special values and the bounds of `roundoff`.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.Gamma

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics Model

/-- A binary32 word. -/
def single (bits : Nat) : Model FloatFormat.binary32 := Model.ofNatBits bits

/-- A binary64 word. -/
def double (bits : Nat) : Model FloatFormat.binary64 := Model.ofNatBits bits

/-! ## The real function -/

/-- The logarithm of the gamma function is Mathlib's `Real.log (Real.Gamma x)`, by definition,
which is the logarithm of `|Γ x|`. -/
example (x : ℝ) :
    FloatLib.Numerics.lgamma x = Real.log (Real.Gamma x) ∧
      FloatLib.Numerics.lgamma x = Real.log |Real.Gamma x| :=
  ⟨rfl, lgamma_eq_log_abs x⟩

/-! ## The theorems at named formats -/

/-- In binary64 and in every direction, a certified `lgamma` of a finite argument that is not
zero or a negative integer is `FloatLib.Numerics.lgamma q` rounded once, and it meets the contract
of one rounding. -/
example (x : Model FloatFormat.binary64) (q : ℚ) (hq : toRat? x = some q)
    (hpole : ∀ m : ℕ, q ≠ -(m : ℚ)) (mode : IEEERoundingMode)
    (hcertified : lgammaCertified x mode = true) :
    lgamma x mode = roundReal FloatFormat.binary64 mode (FloatLib.Numerics.lgamma q) ∧
      RoundsTo FloatFormat.binary64 mode (FloatLib.Numerics.lgamma q)
        (decide (FloatLib.Numerics.lgamma q < 0)) (lgamma x mode) :=
  ⟨lgamma_eq_roundReal (by decide) hq hpole mode hcertified,
    lgamma_roundsTo (by decide) hq hpole mode hcertified⟩

/-- In binary32, a finite `lgamma` to nearest even is within `u |v| + 2 η` of `v = log |Γ x|`,
with or without a certificate. -/
example (x : Model FloatFormat.binary32) (hx : isFinite x = true)
    (hpole : ∀ m : ℕ, toReal x ≠ -(m : ℝ)) (hout : isFinite (lgamma x) = true) :
    MixedError (toReal (lgamma x)) (FloatLib.Numerics.lgamma (toReal x))
      (unitRoundoffAt FloatFormat.binary32) (2 * underflowErrorAt FloatFormat.binary32) :=
  lgamma_rounding x (by decide) hx hpole hout

/-- In binary64 and in every direction, `lgamma` is finite and within `u |v| + 2 η` of
`v = log |Γ x|` where `v` is at least half of `limitTolerance`, `2 ^ -1140`, below the largest
finite number in magnitude. -/
example (x : Model FloatFormat.binary64) (hx : isFinite x = true)
    (hpole : ∀ m : ℕ, toReal x ≠ -(m : ℝ)) (mode : IEEERoundingMode)
    (hrange : |FloatLib.Numerics.lgamma (toReal x)| +
      (AlgebraicRounding.limitTolerance FloatFormat.binary64 : ℝ) / 2 ≤
        toReal (posMaxFinite FloatFormat.binary64)) :
    isFinite (lgamma x mode) = true ∧
      MixedError (toReal (lgamma x mode)) (FloatLib.Numerics.lgamma (toReal x))
        (unitRoundoffIn FloatFormat.binary64 mode)
        (2 * underflowErrorIn FloatFormat.binary64 mode) :=
  lgamma_finite_rounding (by decide) hx hpole hrange mode

/-- The enclosures behind the function converge to `FloatLib.Numerics.lgamma q` at every rational
that is not zero or a negative integer, and enclosure `n` is at most `11 / 2 ^ n` wide. -/
example (q : ℚ) (hq : ∀ m : ℕ, q ≠ -(m : ℚ)) (n : ℕ) :
    RationalInterval.Converges (Enclosure.lgamma q) (FloatLib.Numerics.lgamma q) ∧
      ((Enclosure.lgamma q n).hi : ℝ) - (Enclosure.lgamma q n).lo ≤ 11 / 2 ^ n :=
  ⟨Enclosure.converges_lgamma hq, (Enclosure.lgamma_spec hq n).2⟩

/-- The enclosures of the exponential and of the logarithm that the method composes converge
at every rational, positive for the logarithm. -/
example (q : ℚ) (hq : 0 < q) :
    RationalInterval.Converges (Enclosure.exp q) (Real.exp q) ∧
      RationalInterval.Converges (Enclosure.log q) (Real.log q) :=
  ⟨Enclosure.converges_exp q, Enclosure.converges_log hq⟩

/-! ## Values in the kernel -/

/-- `lgamma (1 / 2) = log √π = 0.57236494`, `lgamma (3 / 2) = -0.12078224`,
`lgamma 3 = log 2 = 0.69314718` and `lgamma 100 = 359.13420`, each certified. -/
example :
    lgammaChecked (single 0x3F000000) = (single 0x3F128682, true) ∧
      lgammaChecked (single 0x3FC00000) = (single 0xBDF75CAE, true) ∧
      lgammaChecked (single 0x40400000) = (single 0x3F317218, true) ∧
      lgammaChecked (single 0x42C80000) = (single 0x43B3912E, true) := by
  decide +kernel

/-- Negative arguments between the poles: `lgamma (-1 / 2) = log (2 √π) = 1.2655121` and
`lgamma (-5 / 2) = -0.056243716`, certified. -/
example :
    lgammaChecked (single 0xBF000000) = (single 0x3FA1FC4D, true) ∧
      lgammaChecked (single 0xC0200000) = (single 0xBD665FD0, true) := by
  decide +kernel

/-- At the least positive number `2 ^ -149` the result is `149 log 2 = 103.27893`, certified. -/
example : lgammaChecked (single 0x00000001) = (single 0x42CE8ED0, true) := by
  decide +kernel

/-- Next to the zeros of `log Γ` at one and at two the result is small and still certified:
`-6.8809458e-8` after one, `-5.0399816e-8` before two and `1.0079966e-7` after two. -/
example :
    lgammaChecked (single 0x3F800001) = (single 0xB393C466, true) ∧
      lgammaChecked (single 0x3FFFFFFF) = (single 0xB358772F, true) ∧
      lgammaChecked (single 0x40000001) = (single 0x33D87733, true) := by
  decide +kernel

/-- The directions: `lgamma (1 / 2)` downward and upward are neighbours, and `lgamma (3 / 2)`,
a negative number, toward zero and downward. -/
example :
    lgammaChecked (single 0x3F000000) .down = (single 0x3F128682, true) ∧
      lgammaChecked (single 0x3F000000) .up = (single 0x3F128683, true) ∧
      lgammaChecked (single 0x3FC00000) .towardZero = (single 0xBDF75CAD, true) ∧
      lgammaChecked (single 0x3FC00000) .down = (single 0xBDF75CAE, true) := by
  decide +kernel

/-- Binary64: `lgamma (1 / 2)`, `lgamma (3 / 2)`, `lgamma 100` and `lgamma (-1 / 2)`,
certified. -/
example :
    lgammaChecked (double 0x3FE0000000000000) = (double 0x3FE250D048E7A1BD, true) ∧
      lgammaChecked (double 0x3FF8000000000000) = (double 0xBFBEEB95B094C191, true) ∧
      lgammaChecked (double 0x4059000000000000) = (double 0x40767225B4879462, true) ∧
      lgammaChecked (double 0xBFE0000000000000) = (double 0x3FF43F89A3F0EDD6, true) := by
  decide +kernel

/-- Binary64 at the number after one: `-1.2816548e-16`, next to `-γ 2 ^ -52` for Euler's
constant `γ`, certified. -/
example : lgammaChecked (double 0x3FF0000000000001) = (double 0xBCA2788CFC6FB617, true) := by
  decide +kernel

/-- The certified word at `1 / 2` is `Real.log (Real.Gamma (1 / 2))` rounded once: the real
function is Mathlib's, by definition. -/
example : single 0x3F128682 =
    roundReal FloatFormat.binary32 .nearest (Real.log (Real.Gamma ((1 / 2 : ℚ) : ℝ))) := by
  have hq : toRat? (single 0x3F000000) = some (1 / 2) := by decide +kernel
  have hvalue : lgammaChecked (single 0x3F000000) = (single 0x3F128682, true) := by
    decide +kernel
  have hpole : ∀ m : ℕ, (1 / 2 : ℚ) ≠ -(m : ℚ) := fun m h => by
    linarith [Nat.cast_nonneg (α := ℚ) m]
  have h := lgamma_eq_roundReal (fmt := FloatFormat.binary32) (by decide) hq hpole .nearest
    (by rw [lgammaCertified, hvalue])
  change _ = roundReal FloatFormat.binary32 .nearest (FloatLib.Numerics.lgamma _)
  rw [← h, Model.lgamma, hvalue]

/-! ## Special values -/

/-- `lgamma 1 = lgamma 2 = +0`. -/
example :
    lgamma (single 0x3F800000) = single 0x00000000 ∧
      lgamma (single 0x40000000) = single 0x00000000 := by
  decide +kernel

/-- The result is `+∞` at both zeros, at the negative integers `-1` and `-2 ^ 24`, and at both
infinities. -/
example :
    lgamma (single 0x00000000) = single 0x7F800000 ∧
      lgamma (single 0x80000000) = single 0x7F800000 ∧
      lgamma (single 0xBF800000) = single 0x7F800000 ∧
      lgamma (single 0xCB800000) = single 0x7F800000 ∧
      lgamma (single 0x7F800000) = single 0x7F800000 ∧
      lgamma (single 0xFF800000) = single 0x7F800000 := by
  decide +kernel

/-- A NaN gives that NaN quieted. -/
example :
    lgamma (single 0x7FC00001) = single 0x7FC00001 ∧
      lgamma (single 0x7FA00001) = single 0x7FE00001 := by
  decide +kernel

/-! ## `roundoff` -/

/-- One call of `lgamma` at a positive argument, in the mixed form: the unit roundoff of the
format times `|log Γ x|`, plus twice the underflow allowance, for a finite result. -/
roundoff mixed theorem lgamma_mixed :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x : Model fmt)
      (hpos : 0 < Model.toReal x) (hpole : ∀ m : ℕ, Model.toReal x ≠ -(m : ℝ))
      (hout : isFinite (lgamma x) = true) =>
    Model.toReal (lgamma x)

/-- The same call in the absolute analysis. -/
roundoff theorem lgamma_bound :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x : Model fmt)
      (hpos : 0 < Model.toReal x) (hpole : ∀ m : ℕ, Model.toReal x ≠ -(m : ℝ))
      (hout : isFinite (lgamma x) = true) =>
    Model.toReal (lgamma x)

/-- The generated mixed bound: the unit roundoff times `|log Γ x|`, plus twice the underflow
allowance. -/
example (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x : Model fmt)
    (hpos : 0 < Model.toReal x) (hpole : ∀ m : ℕ, Model.toReal x ≠ -(m : ℝ))
    (hout : isFinite (lgamma x) = true) :=
  show isFinite x = true → MixedError (toReal (lgamma x)) (FloatLib.Numerics.lgamma (toReal x))
    (unitRoundoffAt fmt) (2 * underflowErrorAt fmt) from lgamma_mixed fmt hfmt x hpos hpole hout

/-- `lgamma` of a computed product of positive numbers: the error of the product is propagated
through the real function with the slope bound `2 / min + max` of `abs_lgamma_sub_lgamma_le`. -/
roundoff theorem lgamma_of_product :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x y : Model fmt)
      (hcomputed : 0 < Model.toReal (Model.mul x y))
      (hexact : 0 < Model.toReal x * Model.toReal y)
      (hpole : ∀ m : ℕ, Model.toReal (Model.mul x y) ≠ -(m : ℝ))
      (hout : isFinite (lgamma (Model.mul x y)) = true) =>
    Model.toReal (lgamma (Model.mul x y))

/-! ## The digamma function -/

/-- The digamma function is the real part of Mathlib's `Complex.digamma`, by definition. For a
positive argument it is the derivative of `log Γ`, and it is the limit of
`log (L + c) - ∑ i < L, 1 / (i + c)`. -/
example (c : ℝ) (hc : 0 < c) :
    FloatLib.Numerics.digamma c = (Complex.digamma c).re ∧
      FloatLib.Numerics.digamma c = deriv (fun t : ℝ => Real.log (Real.Gamma t)) c ∧
      Filter.Tendsto (fun L : ℕ => Real.log ((L : ℝ) + c) -
        ∑ i ∈ Finset.range L, 1 / ((i : ℝ) + c)) Filter.atTop
        (nhds (FloatLib.Numerics.digamma c)) :=
  ⟨rfl, digamma_eq_deriv_log_gamma hc, tendsto_log_sub_harmonic_digamma hc⟩

/-- The Euler–Maclaurin formula behind the enclosures: for `0 < c` and `k ≥ 1`, `ψ c` is within
`4 (2 k - 1)! / (2 π) ^ (2 k) / c ^ (2 k)` of `log c - 1 / (2 c)` less the Bernoulli corrections,
and the series of the Hurwitz zeta function has the same kind of bound. -/
example (s c : ℝ) (hs : 1 < s) (hc : 0 < c) (k : ℕ) (hk : k ≠ 0) (T : ℝ)
    (hT : HasSum (fun i : ℕ => ((i : ℝ) + c) ^ (-s)) T) :
    |FloatLib.Numerics.digamma c - (Real.log c - 1 / (2 * c) -
        ∑ j ∈ Finset.range (2 * k - 1), (bernoulli (j + 2) : ℝ) / ((j : ℝ) + 2) /
          c ^ (j + 2))| ≤
        4 * ((2 * k - 1).factorial : ℝ) / (2 * Real.pi) ^ (2 * k) / c ^ (2 * k) ∧
      |T - (c ^ (1 - s) / (s - 1) + c ^ (-s) / 2 +
          ∑ j ∈ Finset.range (2 * k - 1), (bernoulli (j + 2) : ℝ) / ((j + 2).factorial : ℝ) *
            (∏ i ∈ Finset.range (j + 1), (s + (i : ℝ))) * c ^ (-s - ((j + 1 : ℕ) : ℝ)))| ≤
        4 / (2 * Real.pi) ^ (2 * k) * (∏ i ∈ Finset.range (2 * k - 1), (s + (i : ℝ))) *
          c ^ (-s - ((2 * k - 1 : ℕ) : ℝ)) :=
  ⟨abs_digamma_sub_le hc hk, abs_hasSum_rpow_sub_le hs hc hk hT⟩

/-- The table of Bernoulli numbers that the kernel runs is Mathlib's `bernoulli'`, and its
entries through `B_6` are `1, 1 / 2, 1 / 6, 0, -1 / 30, 0, 1 / 42`. -/
example (n : ℕ) :
    bernoulliTable n = (List.range n).map bernoulli' ∧
      bernoulliTable 7 = [1, 1 / 2, 1 / 6, 0, -1 / 30, 0, 1 / 42] :=
  ⟨bernoulliTable_eq n, by decide +kernel⟩

/-- In binary64 and in every direction, a certified `digamma` of a finite argument that is not
zero or a negative integer is `Numerics.digamma q` rounded once, and it meets the contract of
one rounding. -/
example (x : Model FloatFormat.binary64) (q : ℚ) (hq : toRat? x = some q)
    (hpole : ∀ m : ℕ, q ≠ -(m : ℚ)) (mode : IEEERoundingMode)
    (hcertified : digammaCertified x mode = true) :
    digamma x mode = roundReal FloatFormat.binary64 mode (FloatLib.Numerics.digamma q) ∧
      RoundsTo FloatFormat.binary64 mode (FloatLib.Numerics.digamma q)
        (decide (FloatLib.Numerics.digamma q < 0)) (digamma x mode) :=
  ⟨digamma_eq_roundReal (by decide) hq hpole mode hcertified,
    digamma_roundsTo (by decide) hq hpole mode hcertified⟩

/-- In binary32 and in every direction, `digamma` is finite and within `u |v| + 2 η` of
`v = ψ x` where `v` is at least half of `limitTolerance` below the largest finite number in
magnitude. -/
example (x : Model FloatFormat.binary32) (hx : isFinite x = true)
    (hpole : ∀ m : ℕ, toReal x ≠ -(m : ℝ)) (mode : IEEERoundingMode)
    (hrange : |FloatLib.Numerics.digamma (toReal x)| +
      (AlgebraicRounding.limitTolerance FloatFormat.binary32 : ℝ) / 2 ≤
        toReal (posMaxFinite FloatFormat.binary32)) :
    isFinite (digamma x mode) = true ∧
      MixedError (toReal (digamma x mode)) (FloatLib.Numerics.digamma (toReal x))
        (unitRoundoffIn FloatFormat.binary32 mode)
        (2 * underflowErrorIn FloatFormat.binary32 mode) :=
  digamma_finite_rounding (by decide) hx hpole hrange mode

/-- The enclosures behind the function converge to `Numerics.digamma q` at every rational that
is not zero or a negative integer, and enclosure `n` is at most `10 / 2 ^ n` wide. -/
example (q : ℚ) (hq : ∀ m : ℕ, q ≠ -(m : ℚ)) (n : ℕ) :
    RationalInterval.Converges (Enclosure.digamma q) (FloatLib.Numerics.digamma q) ∧
      ((Enclosure.digamma q n).hi : ℝ) - (Enclosure.digamma q n).lo ≤ 10 / 2 ^ n :=
  ⟨Enclosure.converges_digamma hq, (Enclosure.digamma_spec hq n).2⟩

/-- `ψ 1 = -γ = -0.57721567`, `ψ (1 / 2) = -1.9635100`, `ψ 100 = 4.6001619` and
`ψ (-1 / 2) = 0.036489974`, each certified. -/
example :
    digammaChecked (single 0x3F800000) = (single 0xBF13C468, true) ∧
      digammaChecked (single 0x3F000000) = (single 0xBFFB544C, true) ∧
      digammaChecked (single 0x42C80000) = (single 0x40933487, true) ∧
      digammaChecked (single 0xBF000000) = (single 0x3D157683, true) := by
  decide +kernel

/-- Next to the positive zero `1.4616321…` of `ψ` the result is `-1.2036e-8`, certified. At the
largest finite number it is `88.722839`, and at the least positive number it overflows to
`-∞`, both certified. -/
example :
    digammaChecked (single 0x3FBB16C3) = (single 0xB24EC71E, true) ∧
      digammaChecked (single 0x7F7FFFFF) = (single 0x42B17218, true) ∧
      digammaChecked (single 0x00000001) = (single 0xFF800000, true) := by
  decide +kernel

/-- The directions at `1`, where the result is negative, and binary64 at `1`, `1 / 2` and
`100`. -/
example :
    digammaChecked (single 0x3F800000) .down = (single 0xBF13C468, true) ∧
      digammaChecked (single 0x3F800000) .up = (single 0xBF13C467, true) ∧
      digammaChecked (double 0x3FF0000000000000) = (double 0xBFE2788CFC6FB619, true) ∧
      digammaChecked (double 0x3FE0000000000000) = (double 0xBFFF6A897D3214FC, true) ∧
      digammaChecked (double 0x4059000000000000) = (double 0x40126690D4274475, true) := by
  decide +kernel

/-- Special values: `ψ (+0) = -∞`, `ψ (-0) = +∞`, the default NaN at the negative integer `-1`
and at `-∞`, `ψ (+∞) = +∞`, and a NaN gives that NaN quieted. -/
example :
    digamma (single 0x00000000) = single 0xFF800000 ∧
      digamma (single 0x80000000) = single 0x7F800000 ∧
      digamma (single 0xBF800000) = single 0x7FC00000 ∧
      digamma (single 0xFF800000) = single 0x7FC00000 ∧
      digamma (single 0x7F800000) = single 0x7F800000 ∧
      digamma (single 0x7FA00001) = single 0x7FE00001 := by
  decide +kernel

/-- One call of `digamma` at a positive argument, in the mixed form. -/
roundoff mixed theorem digamma_mixed :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x : Model fmt)
      (hpos : 0 < Model.toReal x) (hpole : ∀ m : ℕ, Model.toReal x ≠ -(m : ℝ))
      (hout : isFinite (digamma x) = true) =>
    Model.toReal (digamma x)

/-- `digamma` of a computed sum of positive numbers: the error of the sum is propagated with
the slope bound `1 / m ^ 2 + 1 / m` of `abs_digamma_sub_digamma_le`. -/
roundoff theorem digamma_of_sum :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (x y : Model fmt)
      (hcomputed : 0 < Model.toReal (Model.add x y))
      (hexact : 0 < Model.toReal x + Model.toReal y)
      (hpole : ∀ m : ℕ, Model.toReal (Model.add x y) ≠ -(m : ℝ))
      (hout : isFinite (digamma (Model.add x y)) = true) =>
    Model.toReal (digamma (Model.add x y))

-- The theorems and the generated bounds rest on the three standard axioms only.
run_cmd do
  for name in [``digamma_eq_roundReal, ``digamma_roundsTo, ``digamma_finite_rounding,
      ``digamma_rounding, ``abs_toReal_digamma_sub_le, ``isFinite_digamma_of_mixedError,
      ``FloatLib.Numerics.digamma_error, ``FloatLib.Numerics.MixedError.digamma,
      ``Enclosure.converges_digamma, ``abs_digamma_sub_le, ``abs_hasSum_rpow_sub_le,
      ``sum_eq_integral_add, ``abs_remainder_le, ``digamma_mixed, ``digamma_of_sum,
      ``lgamma_eq_roundReal, ``lgamma_roundsTo, ``lgamma_finite_rounding,
      ``lgamma_rounding, ``abs_toReal_lgamma_sub_le, ``isFinite_lgamma_of_mixedError,
      ``Enclosure.converges_lgamma, ``Enclosure.lgamma_spec,
      ``AlgebraicRounding.roundLimit_finite_rounding_of_abs_le, ``lgamma_mixed, ``lgamma_bound,
      ``lgamma_of_product, ``FloatLib.Numerics.lgamma_error,
      ``FloatLib.Numerics.MixedError.lgamma] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Conformance.BinaryInterchange.Gamma
