/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Contraction
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Constants
public import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog
public import FloatLib.Floats.Formats.BinaryInterchange.Operations.Payload.Proof

/-!
# A fused multiply-add against a product followed by a sum

The first section holds words on which the two differ, in four formats: with `x` the value
after one and `z` minus the rounded square of `x`, the separate operations give zero and the
fused one gives the low bits of the square. The second section applies the theorems of
`Analysis.Contraction`: an exact product, a power-of-two factor, every rounding direction, and
the condition in general.
-/

@[expose] public section

namespace FloatLibTests.Conformance.BinaryInterchange.Contraction

open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (binaryRadix)

/-- The fused `x * x + z` and the separate one, on the encodings of a format. -/
private abbrev both (fmt : FloatFormat) (x z : Nat) : Nat × Nat :=
  ((Model.fma (Model.ofNatBits (fmt := fmt) x) (Model.ofNatBits x) (Model.ofNatBits z)).toNatBits,
    (Model.add (Model.mul (Model.ofNatBits (fmt := fmt) x) (Model.ofNatBits x))
      (Model.ofNatBits z)).toNatBits)

/-! ## Words on which they differ -/

-- binary32: `x = 1 + 2 ^ -23`, `z = -(1 + 2 ^ -22)`. The square is `1 + 2 ^ -22 + 2 ^ -46`,
-- which rounds to `1 + 2 ^ -22`: the separate result is `+0` and the fused one is `2 ^ -46`.
example : both .binary32 0x3F800001 0xBF800002 = (0x28800000, 0) := by decide +kernel

-- binary16: `x = 1 + 2 ^ -10`, `z = -(1 + 2 ^ -9)`. The fused result is the subnormal `2 ^ -20`.
example : both .binary16 0x3C01 0xBC02 = (0x0010, 0) := by decide +kernel

-- binary64: `x = 1 + 2 ^ -52`, `z = -(1 + 2 ^ -51)`. The fused result is `2 ^ -104`.
example : both .binary64 0x3FF0000000000001 0xBFF0000000000002 = (0x3970000000000000, 0) := by
  decide +kernel

-- E5M2: `x = 1.25`, `z = -1.5`. The square `1.5625` rounds to `1.5`, and the fused result is
-- `0.0625`.
example : both .e5m2 0x3D 0xBE = (0x2C, 0) := by decide +kernel

/-! ## The theorems -/

/-- The naturals up to `1024` as binary16 words. -/
private abbrev word (n : ℕ) : Model .binary16 := ((n : ℕ) : Model .binary16)

/-- A natural up to `1024` is a finite binary16 word with that value. -/
private theorem word_spec {n : ℕ} (hn : n ≤ 1024) :
    Model.isFinite (word n) = true ∧ Model.toReal (word n) = n :=
  Model.toReal_natCast_of_le (fmt := .binary16) (by decide) (by decide) hn

/-- `3 * 5` is exact in binary16, so `fma 3 5 z` is `3 * 5 + z` for every finite `z`. -/
example {z : Model .binary16} (hz : Model.isFinite z = true) :
    Model.fma (word 3) (word 5) z = Model.add (Model.mul (word 3) (word 5)) z := by
  refine Model.fma_eq_add_mul_of_exact (by decide) (word_spec (by decide)).1
    (word_spec (by decide)).1 hz ?_
  rw [show Model.mul (word 3) (word 5) = word 15 by decide +kernel,
    (word_spec (n := 15) (by decide)).2, (word_spec (n := 3) (by decide)).2,
    (word_spec (n := 5) (by decide)).2]
  norm_num

/-- Multiplying by one, in every IEEE format: the product is exact. -/
example {fmt : FloatFormat} (hfmt : fmt.isIEEE = true) {x z : Model fmt}
    (hx : Model.isFinite x = true) (hz : Model.isFinite z = true) :
    Model.fma x (Model.posOne fmt) z = Model.add (Model.mul x (Model.posOne fmt)) z :=
  Model.fma_eq_add_mul_of_toReal_eq_bpow hfmt hx (Model.isFinite_posOne fmt) hz (e := 0)
    (by simp) (.inl le_rfl)
    (by simpa using Model.abs_toReal_le_posMaxFinite_of_isFinite x hx)

/-- Scaling by `1 / 8`, in every IEEE format: when the scaled value is at least the least normal
magnitude, the fused and the separate scaled sum are one word. -/
example {fmt : FloatFormat} (hfmt : fmt.isIEEE = true) {x y z : Model fmt}
    (hx : Model.isFinite x = true) (hy : Model.isFinite y = true) (hz : Model.isFinite z = true)
    (hpower : Model.toReal y = Model.bpow (-3))
    (hnormal : Model.minNormalAt fmt ≤ |Model.toReal x * Model.bpow (-3)|)
    (hrange : |Model.toReal x * Model.bpow (-3)| ≤ Model.toReal (Model.posMaxFinite fmt)) :
    Model.fma x y z = Model.add (Model.mul x y) z :=
  Model.fma_eq_add_mul_of_toReal_eq_bpow hfmt hx hy hz hpower (.inr (.inr hnormal)) hrange

/-- In every rounding direction, an exact product gives the fused and the separate result one
value. -/
example {fmt : FloatFormat} (hfmt : fmt.isIEEE = true) (mode : Model.IEEERoundingMode)
    {x y z : Model fmt} (hx : Model.isFinite x = true) (hy : Model.isFinite y = true)
    (hz : Model.isFinite z = true)
    (hexact : Flocq.GenericRepresentable binaryRadix (Model.fexpOf fmt)
      (Model.toReal x * Model.toReal y))
    (hproduct : |Model.toReal x * Model.toReal y| ≤ Model.toReal (Model.posMaxFinite fmt))
    (hsum : |Model.toReal x * Model.toReal y + Model.toReal z| ≤
      Model.toReal (Model.posMaxFinite fmt)) :
    Model.toReal (Model.fma x y z (mode := mode)) =
      Model.toReal (Model.add (Model.mul x y (mode := mode)) z (mode := mode)) :=
  Model.toReal_fma_eq_toReal_add_mul hfmt mode hx hy hz hexact hproduct hsum

/-- The condition in general: the two values agree exactly when rounding the product first
does not change the rounding of the sum. -/
example {x y z : Model .binary32} (hfused : Model.isFinite (Model.fma x y z) = true)
    (hseparate : Model.isFinite (Model.add (Model.mul x y) z) = true)
    (h : Model.roundAt .binary32 (Model.toReal x * Model.toReal y + Model.toReal z) =
      Model.roundAt .binary32
        (Model.roundAt .binary32 (Model.toReal x * Model.toReal y) + Model.toReal z)) :
    Model.toReal (Model.fma x y z) = Model.toReal (Model.add (Model.mul x y) z) :=
  (Model.toReal_fma_eq_toReal_add_mul_iff (by decide) hfused hseparate).mpr h

/-- The fused operation on finite words is one rounding of the exact dyadic value, in every
format. -/
example {fmt : FloatFormat} {x y z : Model fmt} {dx dy dz : FloatLib.Numerics.Dyadic}
    (hdx : Model.toDyadic? x = some dx) (hdy : Model.toDyadic? y = some dy)
    (hdz : Model.toDyadic? z = some dz) :
    Model.fma x y z = Model.roundDyadic fmt (Model.addDyadic (Model.mulDyadic dx dy) dz) :=
  Model.fma_eq_roundDyadic hdx hdy hdz

end FloatLibTests.Conformance.BinaryInterchange.Contraction
