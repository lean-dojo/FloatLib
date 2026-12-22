/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLibTests.Support.Axioms
public meta import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.IncompleteGammaGrad
public meta import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.RandomGammaGrad
public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.IncompleteGammaThrough
public import FloatLib.Tactic.Roundoff

/-!
# The derivative of a gamma sample in its shape parameter at named formats

`Model.randomGammaGrad` rounds `Numerics.randomGammaGrad a x = -(∂P / ∂a) / (∂P / ∂x)` once
where the result is certified, for every IEEE descriptor and finite arguments `a > 0` and
`x ≥ 0`. `P (a, x)` is the regularized lower incomplete gamma function, and both derivatives
are Mathlib's `deriv`. This module states that at named formats and evaluates values in Lean's
kernel with their certificates.

* The real function: its definition, the density of the gamma distribution, and the form that
  is evaluated.
* The theorems in binary32 and binary64.
* Values in binary32 with their certificates, two directions, values in binary64, certified
  results at `x = 10 ^ -30` within two seconds and at `a = x = 1000` within ten, the special
  values, and the function of E4M3 through binary32 on sixteen pairs.
* The bound that `roundoff` derives for a call from its rounding bound given as a hypothesis.

The kernel evaluates the function at the listed words. A listed certificate makes the word the
real result rounded once, by `randomGammaGrad_eq_roundReal`.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.RandomGammaGrad

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics Model

/-- A binary32 word. -/
def single (bits : Nat) : Model FloatFormat.binary32 := Model.ofNatBits bits

/-- A binary64 word. -/
def double (bits : Nat) : Model FloatFormat.binary64 := Model.ofNatBits bits

/-! ## The real function -/

/-- The function is the quotient of Mathlib's derivatives of the regularized lower incomplete
gamma function, by definition. For `0 < a` and `0 < x` the derivative in `x` exists and is the
density `x ^ (a - 1) exp (-x) / Γ a` of the gamma distribution. -/
example (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    FloatLib.Numerics.randomGammaGrad a x =
        -deriv (fun s : ℝ => FloatLib.Numerics.igamma s x) a /
          deriv (fun t : ℝ => FloatLib.Numerics.igamma a t) x ∧
      HasDerivAt (fun t : ℝ => FloatLib.Numerics.igamma a t)
        (x ^ (a - 1) * Real.exp (-x) / Real.Gamma a) x :=
  ⟨rfl, hasDerivAt_igamma_right ha hx⟩

/-- For `0 < a` and `0 < x` it is `-(∂P / ∂a) exp (x + (1 - a) log x + lgamma a)`, the form that
is evaluated, and it is zero at `x = 0`. -/
example (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    FloatLib.Numerics.randomGammaGrad a x =
        -FloatLib.Numerics.igammaGradA a x *
          Real.exp (x + (1 - a) * Real.log x + FloatLib.Numerics.lgamma a) ∧
      FloatLib.Numerics.randomGammaGrad a 0 = 0 :=
  ⟨randomGammaGrad_eq ha hx, randomGammaGrad_zero a⟩

/-- The enclosures behind the function converge to it at rationals `a > 0` and `x > 0`. -/
example (a x : ℚ) (ha : 0 < a) (hx : 0 < x) :
    RationalInterval.Converges (Enclosure.randomGammaGrad a x ha)
      (FloatLib.Numerics.randomGammaGrad a x) :=
  Enclosure.converges_randomGammaGrad ha hx

/-! ## The theorems at named formats -/

/-- In binary64 and in every direction, a certified `randomGammaGrad` of finite arguments
`a > 0` and `x ≥ 0` is the real result rounded once, and it meets the contract of one
rounding. -/
example (a x : Model FloatFormat.binary64) (p q : ℚ) (ha : toRat? a = some p)
    (hx : toRat? x = some q) (hp : 0 < p) (hq : 0 ≤ q) (mode : IEEERoundingMode)
    (hcertified : randomGammaGradCertified a x mode = true) :
    randomGammaGrad a x mode =
        roundReal FloatFormat.binary64 mode (FloatLib.Numerics.randomGammaGrad p q) ∧
      RoundsTo FloatFormat.binary64 mode (FloatLib.Numerics.randomGammaGrad p q)
        (decide (FloatLib.Numerics.randomGammaGrad p q < 0)) (randomGammaGrad a x mode) :=
  ⟨randomGammaGrad_eq_roundReal (by decide) ha hx hp hq mode hcertified,
    randomGammaGrad_roundsTo (by decide) ha hx hp hq mode hcertified⟩

/-- In binary32 and in every direction, `randomGammaGrad` is finite and within `u |v| + 2 η` of
the real result `v` where `v` is at least half of `limitTolerance` below the largest finite
number. To nearest even every finite result has that bound. -/
example (a x : Model FloatFormat.binary32) (ha : isFinite a = true) (hx : isFinite x = true)
    (hpos : 0 < toReal a) (hnonneg : 0 ≤ toReal x) (mode : IEEERoundingMode)
    (hrange : |FloatLib.Numerics.randomGammaGrad (toReal a) (toReal x)| +
      (AlgebraicRounding.limitTolerance FloatFormat.binary32 : ℝ) / 2 ≤
        toReal (posMaxFinite FloatFormat.binary32)) :
    (isFinite (randomGammaGrad a x mode) = true ∧
        MixedError (toReal (randomGammaGrad a x mode))
          (FloatLib.Numerics.randomGammaGrad (toReal a) (toReal x))
          (unitRoundoffIn FloatFormat.binary32 mode)
          (2 * underflowErrorIn FloatFormat.binary32 mode)) ∧
      (isFinite (randomGammaGrad a x) = true →
        |toReal (randomGammaGrad a x) -
            FloatLib.Numerics.randomGammaGrad (toReal a) (toReal x)| ≤
          unitRoundoffAt FloatFormat.binary32 *
            |FloatLib.Numerics.randomGammaGrad (toReal a) (toReal x)| +
              2 * underflowErrorAt FloatFormat.binary32) :=
  ⟨randomGammaGrad_finite_rounding (by decide) ha hx hpos hnonneg hrange mode,
    abs_toReal_randomGammaGrad_sub_le a x (by decide) ha hx hpos hnonneg⟩

/-! ## Values -/

/-- The derivative is `1.1735630` at `(1, 1)`, `2.5118894` at `(1 / 2, 2)`, `0.54883450` at
`(5 / 2, 3 / 4)` and `1.8151882` at `(3, 10)`, each certified. -/
example :
    randomGammaGradChecked (single 0x3F800000) (single 0x3F800000) =
        (single 0x3F963750, true) ∧
      randomGammaGradChecked (single 0x3F000000) (single 0x40000000) =
        (single 0x4020C2CC, true) ∧
      randomGammaGradChecked (single 0x40200000) (single 0x3F400000) =
        (single 0x3F0C806B, true) ∧
      randomGammaGradChecked (single 0x40400000) (single 0x41200000) =
        (single 0x3FE85816, true) := by
  decide +kernel

/-- `0.0073344565` at `(1, 0.001)`, `0.42279342` at `(0.1, 0.01)`, `5.4352274e-5` at
`(1 / 4, 10 ^ -6)` and `0.94982595` at `(100, 90)`, each certified. -/
example :
    randomGammaGradChecked (single 0x3F800000) (single 0x3A83126F) =
        (single 0x3BF055E1, true) ∧
      randomGammaGradChecked (single 0x3DCCCCCD) (single 0x3C23D70A) =
        (single 0x3ED87861, true) ∧
      randomGammaGradChecked (single 0x3E800000) (single 0x358637BD) =
        (single 0x3863F84F, true) ∧
      randomGammaGradChecked (single 0x42C80000) (single 0x42B40000) =
        (single 0x3F7327CB, true) := by
  decide +kernel

/-- The directions at `(1, 1)`, and binary64 at `(1, 1)`, `(5 / 2, 3 / 4)` and `(3, 10)`. -/
example :
    randomGammaGradChecked (single 0x3F800000) (single 0x3F800000) .down =
        (single 0x3F963750, true) ∧
      randomGammaGradChecked (single 0x3F800000) (single 0x3F800000) .up =
        (single 0x3F963751, true) ∧
      randomGammaGradChecked (double 0x3FF0000000000000) (double 0x3FF0000000000000) =
        (double 0x3FF2C6EA065B996F, true) ∧
      randomGammaGradChecked (double 0x4004000000000000) (double 0x3FE8000000000000) =
        (double 0x3FE1900D5C578CEA, true) ∧
      randomGammaGradChecked (double 0x4008000000000000) (double 0x4024000000000000) =
        (double 0x3FFD0B02C5DC4929, true) := by
  decide +kernel

/-- Special values: `+0` at `x = 0` and `+∞` at `x = +∞`; the default NaN at `a = 0`, at
`x = -1` and at `a = +∞`; and a NaN gives that NaN quieted. -/
example :
    randomGammaGrad (single 0x3F800000) (single 0x00000000) = single 0x00000000 ∧
      randomGammaGrad (single 0x3F800000) (single 0x7F800000) = single 0x7F800000 ∧
      randomGammaGrad (single 0x00000000) (single 0x3F800000) = single 0x7FC00000 ∧
      randomGammaGrad (single 0x3F800000) (single 0xBF800000) = single 0x7FC00000 ∧
      randomGammaGrad (single 0x7F800000) (single 0x3F800000) = single 0x7FC00000 ∧
      randomGammaGrad (single 0x7FA00001) (single 0x3F800000) = single 0x7FE00001 := by
  decide +kernel

set_option compiler.extract_closed false in
-- At `x = 10 ^ -30` the factor `∂P / ∂a` is tiny, about `-1.8 * 10 ^ -305` at `a = 10`, while
-- `randomGammaGrad` is about `7.1 * 10 ^ -30`. The exponential image keeps bits relative to the
-- size of `x ^ a / Γ a`, so binary32 at `a = 2` upward and binary64 at `a = 10`, of
-- `randomGammaGrad` and of `igammaGradA` downward, are certified within two seconds together.
#eval show IO Unit from do
  let start ← IO.monoMsNow
  let certified ← IO.lazyPure fun _ =>
    (randomGammaGradChecked (single 0x40000000) (single 0x0DA24260) .up).2 &&
      (randomGammaGradChecked (double 0x4024000000000000) (double 0x39B4484BFEEBC2A0)).2 &&
      (igammaGradAChecked (double 0x4024000000000000) (double 0x39B4484BFEEBC2A0) .down).2
  let elapsed := (← IO.monoMsNow) - start
  unless certified && elapsed ≤ 2000 do
    throw <| IO.userError s!"gamma gradients at x = 1e-30: certified {certified}, {elapsed} ms"

set_option compiler.extract_closed false in
-- At `a = x = 1000` the logarithm of `x ^ a / Γ (a + 1)` is about 996, the difference of 6,908
-- and 5,912, whose first enclosure is about 20,000 wide. The exponential image takes the power of
-- two of the enclosure at hand, so the binary64 results are certified within ten seconds together.
#eval show IO Unit from do
  let thousand := double 0x408F400000000000
  let start ← IO.monoMsNow
  let results ← IO.lazyPure fun _ =>
    [igammaGradAChecked thousand thousand, randomGammaGradChecked thousand thousand].map
      fun result => (result.1.toNatBits, result.2)
  let elapsed := (← IO.monoMsNow) - start
  unless results = [(0xBF89D6CAAFE66E0B, true), (0x3FF000AEC7B6CAE5, true)] ∧ elapsed ≤ 10000 do
    throw <| IO.userError s!"gamma gradients at a = x = 1000: {results}, {elapsed} ms"

/-! ## Through binary32 -/

/-- At the sixteen pairs of the words `0x30`, `0x34`, `0x38` and `0x3C` of E4M3, the arguments
`1 / 2`, `3 / 4`, `1` and `3 / 2`, the binary32 result of `randomGammaGrad` passes
`throughChecked₂`. In E4M3 the result at `(1, 1)` is `1.125`, the word nearest to `1.1736`. -/
theorem randomGammaGrad_sixteen_pairs :
    [0x30, 0x34, 0x38, 0x3C].all (fun first => [0x30, 0x34, 0x38, 0x3C].all fun second =>
      throughChecked₂ FloatFormat.e4m3 FloatFormat.binary32
        (fun u v => randomGammaGradChecked u v)
        (Model.ofNatBits first) (Model.ofNatBits second)) = true ∧
      through₂ FloatFormat.e4m3 FloatFormat.binary32 (fun u v => randomGammaGrad u v)
        (Model.ofNatBits 0x38) (Model.ofNatBits 0x38) = Model.ofNatBits 0x39 := by
  decide +kernel

/-- In E4M3, `randomGammaGrad 1 1` computed in binary32 and rounded back is the real result
rounded once. -/
theorem randomGammaGrad_one_one_e4m3 :
    RoundsTo FloatFormat.e4m3 .nearest
      (FloatLib.Numerics.randomGammaGrad ((1 : ℚ) : ℝ) ((1 : ℚ) : ℝ))
      (decide (FloatLib.Numerics.randomGammaGrad ((1 : ℚ) : ℝ) ((1 : ℚ) : ℝ) < 0))
      (through₂ FloatFormat.e4m3 FloatFormat.binary32 (fun u v => randomGammaGrad u v)
        (Model.ofNatBits 0x38) (Model.ofNatBits 0x38)) := by
  have ha : toRat? (Model.ofNatBits 0x38 : Model FloatFormat.e4m3) = some 1 := by
    decide +kernel
  exact through_randomGammaGrad_roundsTo (by decide) (by decide) (by decide) ha ha
    (by norm_num) (by norm_num) (by decide +kernel)

/-! ## `roundoff` -/

/-- `roundoff` has no rule for `Numerics.randomGammaGrad`. It reads a call of `randomGammaGrad`
from its rounding bound given as a hypothesis, here in a sum, and the reference is the real
function at the arguments of the call. -/
roundoff mixed theorem randomGammaGrad_add :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (a x y : Model fmt)
      (hrounding : MixedError (Model.toReal (randomGammaGrad a x))
        (FloatLib.Numerics.randomGammaGrad (Model.toReal a) (Model.toReal x))
        (unitRoundoffAt fmt) (2 * underflowErrorAt fmt))
      (hfinite : isFinite (randomGammaGrad a x) = true)
      (hout : isFinite (Model.add (randomGammaGrad a x) y) = true) =>
    Model.toReal (Model.add (randomGammaGrad a x) y)

/-- `randomGammaGrad_rounding` gives the hypothesis at all finite arguments `a > 0` and `x ≥ 0`
with a finite result. -/
example (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (a x y : Model fmt)
    (ha : isFinite a = true) (hx : isFinite x = true)
    (hpos : 0 < toReal a) (hnonneg : 0 ≤ toReal x)
    (hfinite : isFinite (randomGammaGrad a x) = true)
    (hout : isFinite (Model.add (randomGammaGrad a x) y) = true) :
    MixedError (toReal (Model.add (randomGammaGrad a x) y))
      (FloatLib.Numerics.randomGammaGrad (toReal a) (toReal x) + toReal y) 0
      (unitRoundoffAt fmt * |FloatLib.Numerics.randomGammaGrad (toReal a) (toReal x)| +
        2 * underflowErrorAt fmt + halfUlpAt fmt (toReal (randomGammaGrad a x) + toReal y)) :=
  randomGammaGrad_add fmt hfmt a x y
    (randomGammaGrad_rounding a x hfmt ha hx hpos hnonneg hfinite) hfinite hout

-- The theorems and the generated bound rest on the three standard axioms only.
run_cmd do
  for name in [``randomGammaGrad_add, ``randomGammaGrad_eq_roundReal, ``randomGammaGrad_roundsTo,
      ``randomGammaGrad_finite_rounding, ``randomGammaGrad_rounding,
      ``abs_toReal_randomGammaGrad_sub_le, ``Enclosure.converges_randomGammaGrad,
      ``hasDerivAt_igamma_right, ``randomGammaGrad_eq, ``through_randomGammaGrad_roundsTo,
      ``randomGammaGrad_sixteen_pairs, ``randomGammaGrad_one_one_e4m3] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Conformance.BinaryInterchange.RandomGammaGrad
