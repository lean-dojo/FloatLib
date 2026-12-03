/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Through

/-!
# A fused multiply-add against a product followed by a sum

A compiler may contract `x * y + z` into one fused multiply-add. The fused operation rounds
`x * y + z` once, and the separate ones round the product and then the sum, so the two can
differ: in binary32, with `x = y = 1 + 2 ^ -23` and `z = -(1 + 2 ^ -22)`, the product rounds to
`1 + 2 ^ -22`, the separate sum is `0`, and the fused result is `2 ^ -46`.

To nearest and with finite results, their values agree exactly when rounding the product first
does not change the rounding of the sum (`toReal_fma_eq_toReal_add_mul_iff`). That restates the
question on the real grid and is not a test for an inexact product. The condition that a
program can check is that the product is exact:

* `fma_eq_add_mul_of_exact`: for finite words of a format with a signed zero whose product is
  exact, `fma x y z` is the word `add (mul x y) z`, signed zeros and overflow of the sum included.
* `fma_eq_add_mul_of_toReal_eq_bpow`: in particular when one factor is a power of two and the
  product does not fall into the subnormal range, as when a sum is scaled by `1 / 2 ^ k`.
* `toReal_fma_eq_toReal_add_mul`: the same values in every rounding direction of an IEEE
  format, when the exact product is a point of the grid within the finite range.

`fma_eq_roundDyadic` is the fused operation on finite words as one rounding of the exact dyadic
value, in every format.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Floats.Formats FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics (binaryRadix)

variable {fmt : FloatFormat} {x y z : Model fmt}

/-- The fused multiply-add of three finite words is one nearest-even rounding of the exact
dyadic value of `x * y + z`. -/
theorem fma_eq_roundDyadic {dx dy dz : Numerics.Dyadic} (hdx : toDyadic? x = some dx)
    (hdy : toDyadic? y = some dy) (hdz : toDyadic? z = some dz) :
    fma x y z = roundDyadic fmt (addDyadic (mulDyadic dx dy) dz) := by
  have hx := isFinite_eq_true_of_toDyadic?_some hdx
  have hy := isFinite_eq_true_of_toDyadic?_some hdy
  have hz := isFinite_eq_true_of_toDyadic?_some hdz
  simp [Proof.fma_eq_spec, Spec.fma, chooseNaN3_none_of_isFinite x y z hx hy hz,
    isInfinite_eq_false_of_isFinite_eq_true x hx, isInfinite_eq_false_of_isFinite_eq_true y hy,
    isInfinite_eq_false_of_isFinite_eq_true z hz, hdx, hdy, hdz, mulDyadic]

/-- A product of two finite words that denotes the exact product is finite. -/
private theorem isFinite_mul_of_exact (hx : isFinite x = true) (hy : isFinite y = true)
    (hexact : toReal (mul x y) = toReal x * toReal y) : isFinite (mul x y) = true := by
  obtain ⟨dx, hdx⟩ := exists_toDyadic?_of_isFinite hx
  obtain ⟨dy, hdy⟩ := exists_toDyadic?_of_isFinite hy
  have hproduct : (mulDyadic dx dy).toReal = toReal x * toReal y :=
    toReal_mulDyadic_of_toDyadic?_some hdx hdy
  by_contra hfinite
  have hzero : toReal (mul x y) = 0 := by
    rw [toReal_eq, toDyadic?_eq_none_of_isFinite_eq_false (by simpa using hfinite)]
  have hrange : |roundAt fmt (mulDyadic dx dy).toReal| ≤ toReal (posMaxFinite fmt) := by
    rw [hproduct, ← hexact, hzero, roundAt_zero, abs_zero]
    exact (toReal_posMaxFinite_pos fmt).le
  rw [mul_eq_roundDyadic hdx hdy] at hfinite
  exact hfinite ((roundDyadic_spec fmt (mulDyadic dx dy)).1 hrange).1

/--
**Fused and separate agree when the product is exact.** For finite words of a format with a
signed zero whose product `mul x y` denotes the exact product, the fused multiply-add is the
word `add (mul x y) z`: the same value, the same sign of a zero, and the same overflow word.
-/
theorem fma_eq_add_mul_of_exact (hfmt : fmt.supportsSignedZero = true)
    (hx : isFinite x = true) (hy : isFinite y = true) (hz : isFinite z = true)
    (hexact : toReal (mul x y) = toReal x * toReal y) :
    fma x y z = add (mul x y) z := by
  obtain ⟨dx, hdx⟩ := exists_toDyadic?_of_isFinite hx
  obtain ⟨dy, hdy⟩ := exists_toDyadic?_of_isFinite hy
  obtain ⟨dz, hdz⟩ := exists_toDyadic?_of_isFinite hz
  obtain ⟨dm, hdm⟩ := exists_toDyadic?_of_isFinite (isFinite_mul_of_exact hx hy hexact)
  have hproduct : (mulDyadic dx dy).toReal = toReal x * toReal y :=
    toReal_mulDyadic_of_toDyadic?_some hdx hdy
  have hvalue : dm.toReal = (mulDyadic dx dy).toReal := by
    rw [hproduct, ← hexact, toReal_eq, hdm]
  have hsign : dm.negative = (mulDyadic dx dy).negative := by
    rw [sign_eq_signBit_of_toDyadic?_some hdm, mul_eq_roundDyadic hdx hdy,
      signBit_roundDyadic hfmt]
  have hsumValue : (addDyadic dm dz).toReal = (addDyadic (mulDyadic dx dy) dz).toReal := by
    rw [Dyadic.toReal_addDyadic, Dyadic.toReal_addDyadic, hvalue]
  have hcontract := roundDyadic_roundsTo fmt (addDyadic dm dz)
  rw [hsumValue, addDyadic_negative_congr hvalue rfl hsign rfl] at hcontract
  rw [fma_eq_roundDyadic hdx hdy hdz, add_eq_roundDyadic hdm hdz]
  exact (roundDyadic_roundsTo fmt (addDyadic (mulDyadic dx dy) dz)).unique hcontract

/--
**A power-of-two factor.** In an IEEE format, when `y` is a power of two `2 ^ e` and the product
`x * 2 ^ e` is zero, at least the least normal magnitude, or `e` is not negative, and within the
largest finite magnitude, the fused multiply-add is `add (mul x y) z`: such a product is exact.
A sum scaled by `1 / 2 ^ k` is of this kind.
-/
theorem fma_eq_add_mul_of_toReal_eq_bpow (hfmt : fmt.isIEEE = true)
    (hx : isFinite x = true) (hy : isFinite y = true) (hz : isFinite z = true) {e : ℤ}
    (hpower : toReal y = bpow e)
    (hgrid : 0 ≤ e ∨ toReal x = 0 ∨ minNormalAt fmt ≤ |toReal x * bpow e|)
    (hrange : |toReal x * bpow e| ≤ toReal (posMaxFinite fmt)) :
    fma x y z = add (mul x y) z := by
  refine fma_eq_add_mul_of_exact (FloatFormat.supportsSignedZero_eq_true_of_isIEEE fmt hfmt)
    hx hy hz ?_
  have hfinite : isFinite (mul x y) = true :=
    isFinite_mul_of_abs_mul_le_posMaxFinite x y hfmt hx hy (by rwa [← abs_mul, hpower])
  rw [toReal_mul_eq_roundAt x y hfmt hfinite, hpower]
  exact roundAt_of_genericFormat fmt
    (genericFormat_mul_bpow fmt (toReal_genericFormat_of_isFinite x hx) e hgrid)

/--
**Every rounding direction.** In an IEEE format, for finite words whose exact product is a point
of the grid within the largest finite magnitude, and whose exact `x * y + z` is within it too,
the fused multiply-add and the product followed by the sum have the same value in every
rounding direction: neither rounds the product.
-/
theorem toReal_fma_eq_toReal_add_mul (hfmt : fmt.isIEEE = true) (mode : IEEERoundingMode)
    (hx : isFinite x = true) (hy : isFinite y = true) (hz : isFinite z = true)
    (hexact : GenericRepresentable binaryRadix (fexpOf fmt) (toReal x * toReal y))
    (hproduct : |toReal x * toReal y| ≤ toReal (posMaxFinite fmt))
    (hsum : |toReal x * toReal y + toReal z| ≤ toReal (posMaxFinite fmt)) :
    toReal (fma x y z (mode := mode)) =
      toReal (add (mul x y (mode := mode)) z (mode := mode)) := by
  obtain ⟨hfinite, hvalue⟩ := mul_finite_roundAt hfmt (mode := mode) hx hy hproduct
  rw [roundAt_of_genericFormat fmt hexact mode] at hvalue
  rw [(fma_finite_roundAt hfmt hx hy hz hsum).2,
    (add_finite_roundAt hfmt hfinite hz (by rwa [hvalue])).2, hvalue]

/--
**When fused and separate agree.** In an IEEE format, when the fused result, the product and the
sum are finite, the two have the same value exactly when rounding the product first does not
change the rounding of the sum.
-/
theorem toReal_fma_eq_toReal_add_mul_iff (hfmt : fmt.isIEEE = true)
    (hfused : isFinite (fma x y z) = true) (hseparate : isFinite (add (mul x y) z) = true) :
    toReal (fma x y z) = toReal (add (mul x y) z) ↔
      roundAt fmt (toReal x * toReal y + toReal z) =
        roundAt fmt (roundAt fmt (toReal x * toReal y) + toReal z) := by
  obtain ⟨hproduct, -⟩ := isFinite_of_isFinite_add hfmt hseparate
  rw [toReal_fma_eq_roundAt x y z hfmt hfused, toReal_add_eq_roundAt _ z hfmt hseparate,
    toReal_mul_eq_roundAt x y hfmt hproduct]

end Model
end FloatLib.Floats.Formats.BinaryInterchange
