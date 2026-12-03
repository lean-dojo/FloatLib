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
# The exponentially scaled modified Bessel functions at named formats

`Model.besselIe n` rounds `Numerics.besselIe n x = exp (-|x|) I_n x` once where the result is
certified, for every natural order, every IEEE descriptor and every finite argument, and every
result of a finite argument is finite and within `u |v| + 2 η` of the real value. This module
states that at named formats, evaluates values in Lean's kernel with their certificates, and
lets `roundoff` bound programs that call the function.

* The real function: the series of `I_n`, the bounds `|I_n x| ≤ exp |x|` and
  `|exp (-|x|) I_n x| ≤ 1`, and the slope bound two.
* The theorems in binary32 and binary64.
* Values in binary32 with their certificates at the orders zero, one and two, at arguments up to
  `1000` and at the least positive numbers; a result without a certificate; the directions;
  values in binary64; the special values; the bounds that `roundoff` derives; and the function
  of E4M3 through binary32 at sixteen words.

The kernel evaluates the function at the listed words. A listed certificate makes the word the
real result rounded once, by `besselIe_eq_roundReal`.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.BesselIe

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics Model

/-- A binary32 word. -/
def single (bits : Nat) : Model FloatFormat.binary32 := Model.ofNatBits bits

/-- A binary64 word. -/
def double (bits : Nat) : Model FloatFormat.binary64 := Model.ofNatBits bits

/-! ## The real function -/

/-- The scaled function is `exp (-|x|) I_n x`, by definition, and `I_n` is its series at every
real: `I_n x = ∑ (x / 2) ^ (2 k + n) / (k ! (n + k)!)`. -/
example (n : ℕ) (x : ℝ) :
    FloatLib.Numerics.besselIe n x = Real.exp (-|x|) * FloatLib.Numerics.besselI n x ∧
      HasSum (fun k : ℕ =>
        (x / 2) ^ (2 * k + n) / ((k.factorial : ℝ) * ((n + k).factorial : ℝ)))
        (FloatLib.Numerics.besselI n x) :=
  ⟨rfl, hasSum_besselI n x⟩

/-- `|I_n x| ≤ exp |x|`, so the scaled function stays within one in magnitude. `I_n` changes
between two reals by at most `exp (max |u| |v|)` times their distance, and the scaled function
by at most twice their distance. -/
example (n : ℕ) (x u v : ℝ) :
    |FloatLib.Numerics.besselI n x| ≤ Real.exp |x| ∧
      |FloatLib.Numerics.besselIe n x| ≤ 1 ∧
      |FloatLib.Numerics.besselI n u - FloatLib.Numerics.besselI n v| ≤
        Real.exp (max |u| |v|) * |u - v| ∧
      |FloatLib.Numerics.besselIe n u - FloatLib.Numerics.besselIe n v| ≤ 2 * |u - v| :=
  ⟨abs_besselI_le_exp n x, abs_besselIe_le_one n x, abs_besselI_sub_besselI_le_exp n u v,
    abs_besselIe_sub_besselIe_le n u v⟩

/-- The enclosures behind the function converge to `Numerics.besselIe n q` at every rational. -/
example (n : ℕ) (q : ℚ) :
    RationalInterval.Converges (Enclosure.besselIe n q) (FloatLib.Numerics.besselIe n q) :=
  Enclosure.converges_besselIe n q

/-! ## The theorems at named formats -/

/-- In binary64, at every order and in every direction, a certified `besselIe` of a finite
nonzero argument is `exp (-|q|) I_n q` rounded once, and it meets the contract of one rounding
with the sign of `q ^ n`. -/
example (n : ℕ) (x : Model FloatFormat.binary64) (q : ℚ) (hq : toRat? x = some q) (hne : q ≠ 0)
    (mode : IEEERoundingMode) (hcertified : besselIeCertified n x mode = true) :
    besselIe n x mode = roundReal FloatFormat.binary64 mode (FloatLib.Numerics.besselIe n q) ∧
      RoundsTo FloatFormat.binary64 mode (FloatLib.Numerics.besselIe n q)
        (decide (q < 0) && decide (n % 2 = 1)) (besselIe n x mode) :=
  ⟨besselIe_eq_roundReal (by decide) n hq hne mode hcertified,
    besselIe_roundsTo (by decide) n hq hne mode hcertified⟩

/-- The largest finite binary32 number is at least two. -/
theorem two_le_posMaxFinite_binary32 :
    (2 : ℝ) ≤ toReal (posMaxFinite FloatFormat.binary32) := by
  have hq : toRat? (single 0x40000000) = some 2 := by decide +kernel
  have h := abs_toReal_le_posMaxFinite_of_isFinite (single 0x40000000)
    (Algebraic.isFinite_of_toRat?_eq_some hq)
  rw [Algebraic.toReal_of_toRat?_eq_some hq] at h
  simpa using h

/-- In binary32, at every order and in every direction, `besselIe` of a finite argument is
finite and within `u |v| + 2 η` of `v = exp (-|x|) I_n x`, certified or not. -/
example (n : ℕ) (x : Model FloatFormat.binary32) (hx : isFinite x = true)
    (mode : IEEERoundingMode) :
    isFinite (besselIe n x mode) = true ∧
      MixedError (toReal (besselIe n x mode)) (FloatLib.Numerics.besselIe n (toReal x))
        (unitRoundoffIn FloatFormat.binary32 mode)
        (2 * underflowErrorIn FloatFormat.binary32 mode) :=
  besselIe_finite_rounding (by decide) n hx two_le_posMaxFinite_binary32 mode

/-! ## Values -/

/-- The order zero: `0.64503527` at `1 / 2`, `0.46575961` at `1`, `0.12783334` at `10`,
`0.039944379` at `100` and `0.012617240` at `1000`, each certified. -/
example :
    besselIeChecked 0 (single 0x3F000000) = (single 0x3F252108, true) ∧
      besselIeChecked 0 (single 0x3F800000) = (single 0x3EEE780B, true) ∧
      besselIeChecked 0 (single 0x41200000) = (single 0x3E02E6BE, true) ∧
      besselIeChecked 0 (single 0x42C80000) = (single 0x3D239CB8, true) ∧
      besselIeChecked 0 (single 0x447A0000) = (single 0x3C4EB88B, true) := by
  decide +kernel

/-- The order one: `0.15642080` at `1 / 2`, `0.20791042` at `1`, `-0.12126268` at `-10` and
`0.039744153` at `100`, and the order two: `0.10477872` at `5 / 2`. Each is certified. -/
example :
    besselIeChecked 1 (single 0x3F000000) = (single 0x3E202CC6, true) ∧
      besselIeChecked 1 (single 0x3F800000) = (single 0x3E54E678, true) ∧
      besselIeChecked 1 (single 0xC1200000) = (single 0xBDF85892, true) ∧
      besselIeChecked 1 (single 0x42C80000) = (single 0x3D22CAC4, true) ∧
      besselIeChecked 2 (single 0x40200000) = (single 0x3DD6963A, true) := by
  decide +kernel

/-- At the least positive number the order zero rounds to one, and at the least normal number
the order one rounds to half the argument, both certified. At the least positive number the
order one is just below `x / 2`, by about `x² / 2`, closer to the halfway point between zero and
the least positive number than any enclosure of the ladder: the result is the word `+0`, without
a certificate. -/
example :
    besselIeChecked 0 (single 0x00000001) = (single 0x3F800000, true) ∧
      besselIeChecked 1 (single 0x00800000) = (single 0x00400000, true) ∧
      besselIeChecked 1 (single 0x00000001) = (single 0x00000000, false) := by
  decide +kernel

/-- The directions at `1` and `-1`, and binary64 at `1`, `10`, `-100` and `1000`. -/
example :
    besselIeChecked 0 (single 0x3F800000) .down = (single 0x3EEE780B, true) ∧
      besselIeChecked 0 (single 0x3F800000) .up = (single 0x3EEE780C, true) ∧
      besselIeChecked 1 (single 0xBF800000) .down = (single 0xBE54E678, true) ∧
      besselIeChecked 0 (double 0x3FF0000000000000) = (double 0x3FDDCF01629A660E, true) ∧
      besselIeChecked 1 (double 0x3FF0000000000000) = (double 0x3FCA9CCEF9365F00, true) ∧
      besselIeChecked 0 (double 0x4024000000000000) = (double 0x3FC05CD7C13A4CC0, true) ∧
      besselIeChecked 1 (double 0xC059000000000000) = (double 0xBFA459587AE67A92, true) ∧
      besselIeChecked 0 (double 0x408F400000000000) = (double 0x3F89D71158FD95E8, true) := by
  decide +kernel

/-- Special values: the order zero is `1` at `±0` and `+0` at `±∞`. The order one is `±0` at
`±0` and at `±∞`. A NaN gives that NaN quieted. -/
example :
    besselIe 0 (single 0x00000000) = single 0x3F800000 ∧
      besselIe 0 (single 0x80000000) = single 0x3F800000 ∧
      besselIe 0 (single 0x7F800000) = single 0x00000000 ∧
      besselIe 0 (single 0xFF800000) = single 0x00000000 ∧
      besselIe 1 (single 0x00000000) = single 0x00000000 ∧
      besselIe 1 (single 0x80000000) = single 0x80000000 ∧
      besselIe 1 (single 0x7F800000) = single 0x00000000 ∧
      besselIe 1 (single 0xFF800000) = single 0x80000000 ∧
      besselIe 1 (single 0x7FA00001) = single 0x7FE00001 := by
  decide +kernel

/-! ## `roundoff` -/

/-- One call of the scaled function of the order zero, in the mixed form, in a format that
holds two: the finiteness of the argument is the only other condition. -/
roundoff mixed theorem besselIe_mixed :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
      (hrange : 2 ≤ toReal (posMaxFinite fmt)) (x : Model fmt) =>
    Model.toReal (besselIe 0 x)

/-- One call of the order one in the absolute analysis. -/
roundoff theorem besselIe_bound :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
      (hrange : 2 ≤ toReal (posMaxFinite fmt)) (x : Model fmt) =>
    Model.toReal (besselIe 1 x)

/-- The scaled function of a computed product: the error of the product is carried through the
real function, which amplifies it by at most two. -/
roundoff theorem besselIe_of_product :=
  fun (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
      (hrange : 2 ≤ toReal (posMaxFinite fmt)) (x y : Model fmt) =>
    Model.toReal (besselIe 0 (Model.mul x y))

/-! ## E4M3 through binary32 -/

/-- At the words `0x38` to `0x47` of E4M3, the arguments from `1` to `1.875`, the binary32
results of the orders zero and one pass `throughChecked`. In E4M3 the order zero at `1` is
`0.46875`, the word nearest to `0.4658`, and the order one is `0.203125`, the word nearest to
`0.2079`. -/
theorem besselIe_sixteen_words :
    (List.range' 0x38 16).all (fun word =>
      throughChecked FloatFormat.e4m3 FloatFormat.binary32 (fun y => besselIeChecked 0 y)
          (Model.ofNatBits word) &&
        throughChecked FloatFormat.e4m3 FloatFormat.binary32 (fun y => besselIeChecked 1 y)
          (Model.ofNatBits word)) = true ∧
      through FloatFormat.e4m3 FloatFormat.binary32 (fun y => besselIe 0 y)
        (Model.ofNatBits 0x38) = Model.ofNatBits 0x2F ∧
      through FloatFormat.e4m3 FloatFormat.binary32 (fun y => besselIe 1 y)
        (Model.ofNatBits 0x38) = Model.ofNatBits 0x25 := by
  decide +kernel

/-- In E4M3, the scaled function of the order zero at `1`, computed in binary32 and rounded
back, is `Numerics.besselIe 0 1` rounded once. -/
theorem besselIe_one_e4m3 :
    RoundsTo FloatFormat.e4m3 .nearest (FloatLib.Numerics.besselIe 0 ((1 : ℚ) : ℝ)) false
      (through FloatFormat.e4m3 FloatFormat.binary32 (fun y => besselIe 0 y)
        (Model.ofNatBits 0x38)) := by
  have hq : toRat? (Model.ofNatBits 0x38 : Model FloatFormat.e4m3) = some 1 := by decide +kernel
  exact through_besselIe_roundsTo (by decide) (by decide) (by decide) 0 hq one_ne_zero
    (by decide +kernel)

-- The theorems and the generated bounds rest on the three standard axioms only.
run_cmd do
  for name in [``besselIe_eq_roundReal, ``besselIe_roundsTo, ``besselIe_finite_rounding,
      ``besselIe_rounding, ``abs_toReal_besselIe_sub_le, ``isFinite_besselIe,
      ``FloatLib.Numerics.besselIe_error, ``FloatLib.Numerics.MixedError.besselIe,
      ``Enclosure.converges_besselIe, ``hasSum_besselI, ``abs_besselI_le_exp,
      ``abs_besselI_sub_besselI_le_exp, ``abs_besselIe_le_one, ``abs_besselIe_sub_besselIe_le,
      ``through_besselIe_roundsTo, ``besselIe_mixed, ``besselIe_bound, ``besselIe_of_product,
      ``besselIe_sixteen_words, ``besselIe_one_e4m3] do
    FloatLibTests.Support.checkAxioms name

end FloatLibTests.Conformance.BinaryInterchange.BesselIe
