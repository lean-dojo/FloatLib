/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.DecimalInterchange.KernelPath.Root
public import FloatLib.Floats.Formats.DecimalInterchange.Algebraic.Runtime
public import FloatLib.Floats.Formats.DecimalInterchange.Sqrt.Runtime
public import FloatLib.Numerics.Kernel.RootShape
public import FloatLib.Numerics.Kernel.RootProof

/-!
# Kernel path of the decimal square root, reciprocal square root and hypotenuse

`Arithmetic.sqrt` (IEEE 754-2019 §5.4.1) is specified on rational numbers: the radicand is put
on a grid by a rational quotient, an integer square root brackets the root, and comparisons of
rational squares decide the rounding, the `inexact` flag and the tininess.

`sqrtRatio` computes the same outcome for a radicand `(num / den) × 10 ^ (2 × minQuantum)`, a
ratio of natural numbers on the square of the least quantum: the number of digits of the
integer part of the ratio gives the rounding quantum, `Numerics.Kernel.isqrt` the integer
square root of the ratio at the square of that quantum, and comparisons of natural numbers the
increment (`sqrtIncrement`), the `inexact` flag and the tininess. `sqrtRatio_eq` proves it equal
to `sqrtMagnitude` for every format, rounding direction, numerator, nonzero denominator and
preferred exponent.

`sqrtScaled` is `sqrtRatio` of a numerator times a power of ten, given by its exponent
(`sqrtScaled_eq`). The square of the least quantum puts a radicand eight hundred digits up in
decimal64 and twelve thousand in decimal128, and all but the last few of those digits only move
the rounding quantum of the root: `sqrtScaled` keeps the powers of ten that give the radicand
twice the precision less one digits and adds half of the rest to the quantum (`sqrtCancelled`),
so the integer square root is taken of a number of about twice the precision.

Three operations are built on it, each tagged `@[kernel_optimize]` and proved equal to its
specification for every format, rounding direction and datum:

* `sqrt` (`sqrt_eq`), the kernel form of `Arithmetic.sqrt`: the coefficient of a positive
  finite datum at its exponent is such a ratio.
* `rSqrt` (`rSqrt_eq`), the kernel form of `Arithmetic.rSqrt` (§9.2): the reciprocal of a
  positive finite datum is such a ratio.
* `hypot` (`hypot_eq`), the kernel form of `Arithmetic.hypot` (§9.2): the exact sum of the
  squares of two finite data is such a ratio.

A zero and a negative operand of `sqrt` and `rSqrt`, an infinity and a NaN are left to the
specification.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange.KernelPath

open FloatLib.Numerics
open FloatLib.Numerics.Kernel (isqrt isqrt_eq)

/--
The amount, zero or one, by which the integer square root `lower` of `n / scale` is incremented
when the root is rounded in `mode` (`sqrtIncrement_eq`): to nearest by comparing the square of
the midpoint with the radicand, with the parity of `lower` at a tie, and toward positive
infinity when the root is not exact.
-/
def sqrtIncrement (mode : RoundingMode) (lower n scale : Nat) : Nat :=
  rootIncrement mode false 2 lower n scale

/-- `sqrtIncrement` decides the increment of the specification on natural numbers. -/
theorem sqrtIncrement_eq (mode : RoundingMode) (lower n : Nat) {scale : Nat}
    (hscale : 0 < scale) :
    (if mode.sqrtIncrement lower ((n : ℚ) / (scale : ℚ)) then lower + 1 else lower) =
      lower + sqrtIncrement mode lower n scale := by
  rw [RoundingMode.sqrtIncrement_eq_rootIncrement]
  exact rootIncrement_eq mode false 2 lower n hscale

/--
The outcome of the square root of the radicand `(num / den) × 10 ^ (2 × minQuantum)` rounded
into `f`, with `preferred` as the preferred exponent of an exact result (`sqrtRatio_eq`).
-/
def sqrtRatio (f : Format) (mode : RoundingMode) (num den : Nat) (preferred : Int) : Outcome :=
  rootRatioWith isqrt f mode false 2 num den preferred

/-- The unrolled floor-square-root kernel computes the same ratio outcome as the general root
kernel at degree two, for all natural numerators and denominators. -/
theorem sqrtRatio_eq_rootRatio (f : Format) (mode : RoundingMode) (num den : Nat)
    (preferred : Int) :
    sqrtRatio f mode num den preferred = rootRatio f mode false 2 num den preferred := by
  have hroot : isqrt = IntegerRoot.newton 2 := by
    funext value
    rw [isqrt_eq, IntegerRoot.newton_eq_nthRoot, ← IntegerRoot.root_eq_nthRoot]
    exact (FixedWord.IntegerSquareRoot.sqrtNat_eq_sqrt value).symm
  rw [sqrtRatio, rootRatio, hroot]

/--
`sqrtRatio` is the specified square root of the radicand `(num / den) × 10 ^ (2 × minQuantum)`:
the same datum and the same flags, for every format, rounding direction, numerator, nonzero
denominator and preferred exponent.
-/
theorem sqrtRatio_eq (f : Format) (mode : RoundingMode) (num : Nat) {den : Nat}
    (hden : den ≠ 0) (preferred : Int) :
    sqrtRatio f mode num den preferred =
      sqrtMagnitude f mode ((num : ℚ) / (den : ℚ) * (10 : ℚ) ^ (2 * f.minQuantum))
        preferred := by
  rw [sqrtRatio_eq_rootRatio]
  exact rootRatio_eq f mode false 2 num hden preferred

/-- A power of ten as the ratio of two powers of ten on the grid `10 ^ (2 × minQuantum)`. -/
theorem zpow_eq_ratio (f : Format) (e : Int) {a b : Nat}
    (hab : (a : Int) - (b : Int) = e + f.bias + f.bias) :
    (10 : ℚ) ^ e = (10 : ℚ) ^ a / (10 : ℚ) ^ b * (10 : ℚ) ^ (2 * f.minQuantum) :=
  zpow_eq_degree_ratio f 2 e (by omega)

/--
Omit `100 ^ cancelled` from the numerator and add `cancelled` to the shift on the least-quantum
grid, taking the full radicand to be non-tiny. For a positive denominator and
`100 ^ (3 * f.declets) ≤ scaled / den`, `sqrtCancelled_eq` justifies both shortcuts.
-/
def sqrtCancelled (f : Format) (mode : RoundingMode) (scaled den cancelled : Nat)
    (preferred : Int) : Outcome :=
  rootRatioWith isqrt f mode false 2 scaled den preferred (shiftOffset := cancelled) (tiny := false)

/--
`sqrtRatio f mode (num × 10 ^ scale) den preferred` (`sqrtScaled_eq`) without the power
`10 ^ scale` when it is large: `least` powers of ten (twice the precision less two, plus a bound
on the digits of the denominator), or one more for the parity of `scale`, give the radicand
twice the precision less one digits, and the other powers, an even number, only move the
rounding quantum of the root.
-/
def sqrtScaled (f : Format) (mode : RoundingMode) (num den scale : Nat) (preferred : Int) :
    Outcome :=
  (fun least =>
    Bool.casesOn (motive := fun _ => Outcome)
      (Bool.and (Nat.ble 1 num) (Nat.ble least scale))
      (sqrtRatio f mode (Nat.mul num (Nat.pow 10 scale)) den preferred)
      ((fun kept =>
          sqrtCancelled f mode (Nat.mul num (Nat.pow 10 kept)) den
            (Nat.div (Nat.sub scale kept) 2) preferred)
        (Nat.add least (Nat.mod (Nat.sub scale least) 2))))
    (Nat.add (Nat.mul 6 f.declets) (digitBound den))

/-- Multiplying the radicand and scale by the same positive factor preserves the increment.
The general identity `rootIncrement_mul` does not require the positive-scale premise. -/
theorem sqrtIncrement_mul (mode : RoundingMode) (lower n : Nat) {scale k : Nat}
    (hscale : 0 < scale) (hk : 0 < k) :
    sqrtIncrement mode lower (n * k) (scale * k) = sqrtIncrement mode lower n scale := by
  have scaled := sqrtIncrement_eq mode lower (n * k) (Nat.mul_pos hscale hk)
  have ratio : ((n * k : Nat) : ℚ) / ((scale * k : Nat) : ℚ) = (n : ℚ) / (scale : ℚ) := by
    push_cast
    exact mul_div_mul_right _ _ (by exact_mod_cast hk.ne')
  rw [ratio, sqrtIncrement_eq mode lower n hscale] at scaled
  exact (Nat.add_left_cancel scaled).symm

/--
`sqrtCancelled` is `sqrtRatio` of the radicand with the cancelled power of one hundred, when
the denominator is positive and `scaled / den` has at least twice the precision less one digits.
-/
theorem sqrtCancelled_eq (f : Format) (mode : RoundingMode) {scaled den : Nat} (hden : 0 < den)
    (hq : 100 ^ (3 * f.declets) ≤ scaled / den) (cancelled : Nat) (preferred : Int) :
    sqrtCancelled f mode scaled den cancelled preferred =
      sqrtRatio f mode (scaled * 100 ^ cancelled) den preferred :=
  rootRatioWith_cancel isqrt f mode false (degree := 2) (by decide) hden hq cancelled preferred

/--
`sqrtScaled` is `sqrtRatio` of the numerator with its power of ten, for every format, rounding
direction, numerator, nonzero denominator, scale and preferred exponent.
-/
theorem sqrtScaled_eq (f : Format) (mode : RoundingMode) (num : Nat) {den : Nat}
    (hden : den ≠ 0) (scale : Nat) (preferred : Int) :
    sqrtScaled f mode num den scale preferred =
      sqrtRatio f mode (num * 10 ^ scale) den preferred := by
  unfold sqrtScaled
  generalize hleast : Nat.add (Nat.mul 6 f.declets) (digitBound den) = least
  beta_reduce
  cases hnum : Nat.ble 1 num
  · rfl
  cases hle : Nat.ble least scale
  · rfl
  have hn : 0 < num := Nat.le_of_ble_eq_true hnum
  have hls : least ≤ scale := Nat.le_of_ble_eq_true hle
  have hd : 0 < den := Nat.pos_of_ne_zero hden
  generalize hkept : least + (scale - least) % 2 = kept
  have hks : kept + 2 * ((scale - kept) / 2) = scale := by omega
  -- The kept power gives the radicand twice the precision less one digits.
  have hq : 100 ^ (3 * f.declets) ≤ num * 10 ^ kept / den := by
    have hk : least ≤ kept := by omega
    rw [Nat.le_div_iff_mul_le hd, show (100 : Nat) = 10 ^ 2 from rfl, ← Nat.pow_mul]
    calc 10 ^ (2 * (3 * f.declets)) * den
        ≤ 10 ^ (2 * (3 * f.declets)) * 10 ^ digitBound den :=
          Nat.mul_le_mul_left _ (lt_ten_pow_digitBound den).le
      _ = 10 ^ least := by
          rw [← Nat.pow_add, ← hleast, show 2 * (3 * f.declets) = 6 * f.declets by omega]
          rfl
      _ ≤ 10 ^ kept := Nat.pow_le_pow_right (by decide) hk
      _ ≤ num * 10 ^ kept := Nat.le_mul_of_pos_left _ hn
  change sqrtCancelled f mode (num * 10 ^ (least + (scale - least) % 2)) den
    ((scale - (least + (scale - least) % 2)) / 2) preferred = _
  rw [hkept, sqrtCancelled_eq f mode hd hq, Nat.mul_assoc, show (100 : Nat) = 10 ^ 2 from rfl,
    ← Nat.pow_mul, ← Nat.pow_add, hks]

/--
Kernel form of `Arithmetic.sqrt` (`sqrt_eq`): the coefficient of a positive finite datum is put
on the grid `10 ^ (2 × minQuantum)` as a ratio of natural numbers, and `sqrtRatio` rounds its
root with half the quantum exponent, rounded down, as the preferred exponent. A zero, a
negative datum, an infinity and a NaN are left to the specification.
-/
def sqrt (f : Format) (mode : RoundingMode) (x : Datum) : Outcome :=
  Datum.casesOn (motive := fun _ => Outcome) x
    (fun s c q =>
      Bool.casesOn (motive := fun _ => Outcome) (Bool.or s (Nat.beq c 0))
        (offsets3 q f.bias f.bias fun above below =>
          sqrtScaled f mode c (Nat.pow 10 below) above (q / 2))
        (Arithmetic.sqrt f mode x))
    (fun _ => Arithmetic.sqrt f mode x) (fun _ _ _ => Arithmetic.sqrt f mode x)

/--
IEEE 754-2019 §5.4.1 `squareRoot` on decimal data is its kernel form, for every format, rounding
direction and datum: the same datum and the same flags.
-/
@[kernel_optimize] theorem sqrt_eq (f : Format) (mode : RoundingMode) (x : Datum) :
    Arithmetic.sqrt f mode x = sqrt f mode x := by
  rcases x with ⟨s, c, q⟩ | s | ⟨s, t, p⟩ <;> try rfl
  cases s
  · rcases c with _ | c
    · rfl
    · change _ = offsets3 q f.bias f.bias fun above below =>
        sqrtScaled f mode (c + 1) (Nat.pow 10 below) above (q / 2)
      rw [offsets3_eq]
      simp only [Nat.pow_eq]
      generalize ha : (q + f.bias + f.bias).toNat = a
      generalize hb : (-(q + f.bias + f.bias)).toNat = b
      have hab : (a : Int) - (b : Int) = q + f.bias + f.bias := by omega
      have hspec : Arithmetic.sqrt f mode (.finite false (c + 1) q) =
          sqrtMagnitude f mode (((c + 1 : Nat) : ℚ) * (10 : ℚ) ^ q) (q / 2) := by
        simp [Arithmetic.sqrt]
      rw [hspec, sqrtScaled_eq f mode _ (by positivity), sqrtRatio_eq f mode _ (by positivity),
        zpow_eq_ratio f q hab]
      congr 1
      push_cast
      ring
  · rfl

/--
Kernel form of `Arithmetic.rSqrt` (`rSqrt_eq`): the reciprocal of a positive finite datum is
put on the grid `10 ^ (2 × minQuantum)` as a ratio of natural numbers, and `sqrtRatio` rounds
its root with half the negated quantum exponent, rounded down, as the preferred exponent. A
zero, a negative datum, an infinity and a NaN are left to the specification.
-/
def rSqrt (f : Format) (mode : RoundingMode) (x : Datum) : Outcome :=
  Datum.casesOn (motive := fun _ => Outcome) x
    (fun s c q =>
      Bool.casesOn (motive := fun _ => Outcome) (Bool.or s (Nat.beq c 0))
        (offsets3 (-q) f.bias f.bias fun above below =>
          sqrtScaled f mode 1 (Nat.mul c (Nat.pow 10 below)) above ((-q) / 2))
        (Arithmetic.rSqrt f mode x))
    (fun _ => Arithmetic.rSqrt f mode x) (fun _ _ _ => Arithmetic.rSqrt f mode x)

/--
IEEE 754-2019 §9.2 `rSqrt` on decimal data is its kernel form, for every format, rounding
direction and datum: the same datum and the same flags.
-/
@[kernel_optimize] theorem rSqrt_eq (f : Format) (mode : RoundingMode) (x : Datum) :
    Arithmetic.rSqrt f mode x = rSqrt f mode x := by
  rcases x with ⟨s, c, q⟩ | s | ⟨s, t, p⟩ <;> try rfl
  cases s
  · rcases c with _ | c
    · rfl
    · change _ = offsets3 (-q) f.bias f.bias fun above below =>
        sqrtScaled f mode 1 (Nat.mul (c + 1) (Nat.pow 10 below)) above ((-q) / 2)
      rw [offsets3_eq]
      simp only [Nat.mul_eq, Nat.pow_eq]
      generalize ha : (-q + f.bias + f.bias).toNat = a
      generalize hb : (-(-q + f.bias + f.bias)).toNat = b
      have hab : (a : Int) - (b : Int) = -q + f.bias + f.bias := by omega
      have hspec : Arithmetic.rSqrt f mode (.finite false (c + 1) q) =
          sqrtMagnitude f mode ((((c + 1 : Nat) : ℚ) * (10 : ℚ) ^ q)⁻¹) ((-q) / 2) := by
        simp [Arithmetic.rSqrt]
      rw [hspec, sqrtScaled_eq f mode _ (Nat.mul_ne_zero (Nat.succ_ne_zero c) (by positivity)),
        Nat.one_mul,
        sqrtRatio_eq f mode _ (Nat.mul_ne_zero (Nat.succ_ne_zero c) (by positivity)),
        mul_inv, ← zpow_neg, zpow_eq_ratio f (-q) hab]
      congr 1
      push_cast
      field_simp
  · rfl

/--
Kernel form of `Arithmetic.hypot` (`hypot_eq`): the exact sum of the squares of two finite data
is a natural number at twice the smaller of the two quantum exponents, and `sqrtScaled` rounds
its root with that smaller exponent as the preferred exponent. An infinity and a NaN are left
to the specification.
-/
def hypot (f : Format) (mode : RoundingMode) (x y : Datum) : Outcome :=
  Datum.casesOn (motive := fun _ => Outcome) x
    (fun _ cx qx => Datum.casesOn (motive := fun _ => Outcome) y
      (fun _ cy qy =>
        gaps qx qy fun a b =>
          (fun least =>
            offsets3 (Int.add least least) f.bias f.bias fun above below =>
              sqrtScaled f mode
                (Nat.add (Nat.mul (Nat.pow cx 2) (Nat.pow 100 a))
                  (Nat.mul (Nat.pow cy 2) (Nat.pow 100 b)))
                (Nat.pow 10 below) above least)
            (Bool.casesOn (motive := fun _ => Int) (Nat.beq b 0) qx qy))
      (fun _ => Arithmetic.hypot f mode x y) (fun _ _ _ => Arithmetic.hypot f mode x y))
    (fun _ => Arithmetic.hypot f mode x y) (fun _ _ _ => Arithmetic.hypot f mode x y)

/--
IEEE 754-2019 §9.2 `hypot` on decimal data is its kernel form, for every format, rounding
direction and pair of data: the same datum and the same flags.
-/
@[kernel_optimize] theorem hypot_eq (f : Format) (mode : RoundingMode) (x y : Datum) :
    Arithmetic.hypot f mode x y = hypot f mode x y := by
  rcases x with ⟨sx, cx, qx⟩ | sx | ⟨sx, tx, px⟩ <;>
    rcases y with ⟨sy, cy, qy⟩ | sy | ⟨sy, ty, py⟩ <;> try rfl
  have hten : (10 : ℚ) ≠ 0 := by norm_num
  have hadd : ∀ m n : Int, Int.add m n = m + n := fun _ _ => rfl
  have hleast : Bool.rec (motive := fun _ => Int) qx qy (Nat.beq (qy - qx).toNat 0) =
      min qx qy := by
    by_cases h : qy ≤ qx
    · have hzero : (qy - qx).toNat = 0 := by omega
      rw [hzero, min_eq_right h]
      rfl
    · obtain ⟨k, hk⟩ : ∃ k, (qy - qx).toNat = k + 1 := ⟨(qy - qx).toNat - 1, by omega⟩
      rw [hk, min_eq_left (by omega)]
      rfl
  change sqrtMagnitude f mode
      (Datum.finiteValue sx cx qx ^ 2 + Datum.finiteValue sy cy qy ^ 2) (min qx qy) =
    gaps qx qy fun a b =>
      (fun least =>
        offsets3 (Int.add least least) f.bias f.bias fun above below =>
          sqrtScaled f mode
            (Nat.add (Nat.mul (Nat.pow cx 2) (Nat.pow 100 a))
              (Nat.mul (Nat.pow cy 2) (Nat.pow 100 b)))
            (Nat.pow 10 below) above least)
        (Bool.casesOn (motive := fun _ => Int) (Nat.beq b 0) qx qy)
  rw [gaps_eq]
  dsimp only
  rw [hleast, offsets3_eq]
  simp only [hadd, Nat.mul_eq, Nat.pow_eq, Nat.add_eq]
  generalize hm : min qx qy = m
  generalize ha : (qx - qy).toNat = a
  generalize hb : (qy - qx).toNat = b
  have hqx : m + (a : Int) = qx := by omega
  have hqy : m + (b : Int) = qy := by omega
  generalize hA : (m + m + f.bias + f.bias).toNat = A
  generalize hB : (-(m + m + f.bias + f.bias)).toNat = B
  have hAB : (A : Int) - (B : Int) = m + m + f.bias + f.bias := by omega
  have hsquare := zpow_eq_ratio f (m + m) hAB
  rw [zpow_add₀ hten, ← pow_two] at hsquare
  have hx : (10 : ℚ) ^ qx = (10 : ℚ) ^ m * (10 : ℚ) ^ a := by
    rw [← zpow_natCast (10 : ℚ) a, ← zpow_add₀ hten, hqx]
  have hy : (10 : ℚ) ^ qy = (10 : ℚ) ^ m * (10 : ℚ) ^ b := by
    rw [← zpow_natCast (10 : ℚ) b, ← zpow_add₀ hten, hqy]
  have h100 : ∀ k : Nat, (100 : ℚ) ^ k = ((10 : ℚ) ^ k) ^ 2 := fun k => by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [sqrtScaled_eq f mode _ (by positivity), sqrtRatio_eq f mode _ (by positivity), ← sq_abs,
    Datum.finiteValue_abs, ← sq_abs (Datum.finiteValue sy cy qy), Datum.finiteValue_abs, hx, hy]
  congr 1
  push_cast
  rw [h100 a, h100 b,
    show ∀ sum : ℚ, sum * (10 : ℚ) ^ A / (10 : ℚ) ^ B * (10 : ℚ) ^ (2 * f.minQuantum) =
      sum * ((10 : ℚ) ^ A / (10 : ℚ) ^ B * (10 : ℚ) ^ (2 * f.minQuantum)) from
      fun sum => by ring,
    ← hsquare]
  ring

/-! ## Kernel shapes -/

kernel_shape sqrtIncrement inlining [rootIncrement]
kernel_shape sqrtRatio inlining [rootRatioWith, rootIncrement]
kernel_shape sqrtCancelled inlining [rootRatioWith, rootIncrement]
kernel_shape sqrtScaled
kernel_shape sqrt
kernel_shape rSqrt
kernel_shape hypot

end FloatLib.Floats.Formats.DecimalInterchange.KernelPath
