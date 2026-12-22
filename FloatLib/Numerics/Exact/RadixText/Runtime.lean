/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Positional character conversion

Printing and scanning take the radix as a parameter, so decimal and hexadecimal text use the same
implementation with different syntax parameters. The scanner takes a digit decoder and leaves the
first nondigit and its suffix unconsumed, while magnitude parsing adds a radix point and leaves
exponent syntax to its caller, and each fractional digit subtracts `fractionScale` exponent units.
-/

@[expose] public section

namespace FloatLib.Numerics.RadixText

/-- Digits in printing order, including one digit for zero. Compiled code splits a long number
at powers of the radix (`naturalDigits_eq_compiled`), so it takes a few long divisions and
not one for each digit. -/
def naturalDigits (value radix : Nat) : List Char :=
  if value = 0 then ['0'] else ((Nat.digits radix value).reverse.map Nat.digitChar)

namespace Compiled

/-- The powers `power`, `power ^ 2`, `power ^ 4`, … up to `value`, the largest first, before
`larger`. -/
def squares (value power : Nat) (larger : List Nat) : List Nat :=
  if 1 < power ∧ power ≤ value then squares value (power * power) (power :: larger) else larger
termination_by value + 1 - power
decreasing_by
  rename_i h
  have : power * 2 ≤ power * power := Nat.mul_le_mul_left power h.1
  omega

/-- The digits of `value` before `tail`, with zeros in front to a digit count of `2 ^ n`, for the
`n` powers `radix ^ 2 ^ (n - 1)`, …, `radix`. -/
def padded : List Nat → Nat → List Char → List Char
  | [], value, tail => value.digitChar :: tail
  | power :: powers, value, tail =>
      padded powers (value / power) (padded powers (value % power) tail)

/-- The digits of `value` before `tail`, without zeros in front, for powers as in `padded`. -/
def leading : List Nat → Nat → List Char → List Char
  | [], value, tail => value.digitChar :: tail
  | power :: powers, value, tail =>
      if value < power then leading powers value tail
      else leading powers (value / power) (padded powers (value % power) tail)

/-- `RadixText.naturalDigits` as compiled code runs it: `value` is divided by the largest of the
powers `radix`, `radix ^ 2`, `radix ^ 4`, … up to it, and the quotient and the remainder by the next
one, so the numbers halve in length at each level. A number below `2 ^ 1024` takes the loop of
`Nat.toDigits`, one digit at a time. -/
def naturalDigits (value radix : Nat) : List Char :=
  if radix ≤ 1 then RadixText.naturalDigits value radix
  else if value.log2 < 1024 then Nat.toDigits radix value
  else leading (squares value radix []) value []

/-- The loop of `Nat.toDigits` gives the digits in printing order. -/
theorem toDigits_eq {radix : Nat} (hradix : 1 < radix) (value : Nat) :
    Nat.toDigits radix value = RadixText.naturalDigits value radix := by
  induction value using Nat.strong_induction_on with
  | _ value ih =>
    by_cases hzero : value = 0
    · subst hzero
      simp only [RadixText.naturalDigits, ↓reduceIte, Nat.toDigits_zero]
    rw [Nat.toDigits_eq_ite hradix]
    split
    · rename_i hlt
      simp [RadixText.naturalDigits, hzero, Nat.digits_of_lt radix value hzero hlt]
    · rename_i hge
      have hpos : 0 < value := by omega
      have hquotient : value / radix ≠ 0 := (Nat.div_pos (by omega) (by omega)).ne'
      rw [ih _ (Nat.div_lt_self hpos hradix)]
      simp only [RadixText.naturalDigits, hpos.ne', hquotient, ↓reduceIte,
        Nat.digits_def' hradix hpos, List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil]

/-- The powers `radix ^ 2 ^ (n - 1)`, …, `radix ^ 2`, `radix`. -/
def powers (radix : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => radix ^ 2 ^ n :: powers radix n

/-- `squares` gives the powers of `radix` up to one beyond which `value` lies. -/
theorem squares_eq (value radix n : Nat) (hradix : 1 < radix) :
    ∃ m, squares value (radix ^ 2 ^ n) (powers radix n) = powers radix m ∧
      value < radix ^ 2 ^ m := by
  by_cases h : radix ^ 2 ^ n ≤ value
  · have hone : 1 < radix ^ 2 ^ n := Nat.one_lt_pow (by positivity) hradix
    have _hlt : radix ^ 2 ^ n < radix ^ 2 ^ (n + 1) :=
      Nat.pow_lt_pow_right hradix (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))
    obtain ⟨m, hm⟩ := squares_eq value radix (n + 1) hradix
    refine ⟨m, ?_, hm.2⟩
    rw [squares, ite_eq_left ⟨hone, h⟩, ← pow_two, ← pow_mul, ← pow_succ]
    exact hm.1
  · exact ⟨n, by rw [squares, ite_eq_right fun hc => h hc.2], not_le.mp h⟩
termination_by value + 1 - radix ^ 2 ^ n

/-- The `n` low digits of `value`, the last one first, with zeros where it has fewer. -/
def low (radix : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, value => value % radix :: low radix n (value / radix)

/-- The low digits split at a power of the radix. -/
theorem low_add (radix a b value : Nat) :
    low radix (a + b) value =
      low radix a (value % radix ^ a) ++ low radix b (value / radix ^ a) := by
  induction a generalizing value with
  | zero => simp [low]
  | succ a ih =>
    rw [Nat.add_right_comm, low, low, ih, pow_succ', Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl), Nat.div_div_eq_div_mul]
    rfl

/-- The digits of a number split at a power of the radix that it reaches. -/
theorem digits_eq_low_append {radix : Nat} (hradix : 1 < radix) (a value : Nat)
    (h : radix ^ a ≤ value) :
    Nat.digits radix value =
      low radix a (value % radix ^ a) ++ Nat.digits radix (value / radix ^ a) := by
  induction a generalizing value with
  | zero => simp [low]
  | succ a ih =>
    have hpos : 0 < value := lt_of_lt_of_le (Nat.pow_pos (by omega)) h
    rw [Nat.digits_def' hradix hpos, ih (value / radix)
      ((Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [← pow_succ])), low, pow_succ',
      Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl), Nat.div_div_eq_div_mul]
    rfl

/-- `padded` writes the `2 ^ n` low digits. -/
theorem padded_eq (radix n value : Nat) (tail : List Char) (h : value < radix ^ 2 ^ n) :
    padded (powers radix n) value tail =
      (low radix (2 ^ n) value).reverse.map Nat.digitChar ++ tail := by
  induction n generalizing value tail with
  | zero => simp [powers, padded, low, Nat.mod_eq_of_lt (by simpa using h)]
  | succ n ih =>
    have hpos : 0 < radix ^ 2 ^ n := by
      rcases Nat.eq_zero_or_pos radix with rfl | hr
      · simp at h
      · exact Nat.pow_pos hr
    have hhigh : value / radix ^ 2 ^ n < radix ^ 2 ^ n := by
      rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add, ← two_mul, ← pow_succ']
      exact h
    rw [powers, padded, ih _ _ hhigh, ih _ _ (Nat.mod_lt _ hpos), pow_succ' 2 n, two_mul, low_add]
    simp

/-- `leading` writes the digits of a positive number. -/
theorem leading_eq {radix : Nat} (hradix : 1 < radix) (n value : Nat) (tail : List Char)
    (hpos : 0 < value) (h : value < radix ^ 2 ^ n) :
    leading (powers radix n) value tail =
      (Nat.digits radix value).reverse.map Nat.digitChar ++ tail := by
  induction n generalizing value tail with
  | zero =>
    simp [powers, leading, Nat.digits_of_lt radix value hpos.ne' (by simpa using h)]
  | succ n ih =>
    have hpower : 0 < radix ^ 2 ^ n := Nat.pow_pos (by omega)
    rw [powers, leading]
    split
    · rename_i hlt
      exact ih _ _ hpos hlt
    · rename_i hge
      have hle : radix ^ 2 ^ n ≤ value := not_lt.mp hge
      have hhigh : value / radix ^ 2 ^ n < radix ^ 2 ^ n := by
        rw [Nat.div_lt_iff_lt_mul hpower, ← pow_add, ← two_mul, ← pow_succ']
        exact h
      rw [ih _ _ (Nat.div_pos hle hpower) hhigh, padded_eq _ _ _ _ (Nat.mod_lt _ hpower),
        digits_eq_low_append hradix (2 ^ n) value hle]
      simp

end Compiled

/-- Compiled calls of `naturalDigits` run `Compiled.naturalDigits`: the two are equal. -/
@[csimp] theorem naturalDigits_eq_compiled : @naturalDigits = @Compiled.naturalDigits := by
  funext value radix
  unfold Compiled.naturalDigits
  split
  · rfl
  · rename_i hradix
    have hradix : 1 < radix := not_le.mp hradix
    split
    · exact (Compiled.toDigits_eq hradix value).symm
    · rename_i hlong
      have hpos : 0 < value := Nat.pos_of_ne_zero fun hzero => hlong (by simp [hzero])
      obtain ⟨n, hsquares, hlt⟩ := Compiled.squares_eq value radix 0 hradix
      have hstart : Compiled.squares value radix [] = Compiled.powers radix n := by
        simpa [Compiled.powers] using hsquares
      rw [hstart, Compiled.leading_eq hradix n value [] hpos hlt]
      simp [naturalDigits, hpos.ne']

/-- Read a maximal digit prefix, returning its value, length, and unconsumed suffix. -/
def scanDigits (characters : List Char) (accumulator radix : Nat)
    (readDigit : Char → Option Nat) : Nat × Nat × List Char :=
  match characters with
  | [] => (accumulator, 0, [])
  | character :: rest =>
      match readDigit character with
      | none => (accumulator, 0, character :: rest)
      | some digit =>
          let result := scanDigits rest (accumulator * radix + digit) radix readDigit
          (result.1, result.2.1 + 1, result.2.2)

/-- Parse an unsigned significand and exponent with caller-supplied radix and exponent syntax. -/
def parseMagnitude (characters : List Char) (radix : Nat)
    (readDigit : Char → Option Nat) (readExponent : List Char → Option Int)
    (fractionScale : Int) : Option (Nat × Int) := do
  let (whole, wholeCount, rest) := scanDigits characters 0 radix readDigit
  match rest with
  | '.' :: fraction =>
      let (significand, fractionCount, tail) := scanDigits fraction whole radix readDigit
      if wholeCount + fractionCount = 0 then none
      else
        let exponent ← readExponent tail
        some (significand, exponent - (fractionCount : Int) * fractionScale)
  | tail =>
      if wholeCount = 0 then none
      else
        let exponent ← readExponent tail
        some (whole, exponent)

end FloatLib.Numerics.RadixText
