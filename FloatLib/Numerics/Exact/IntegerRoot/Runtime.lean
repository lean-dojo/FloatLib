/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Kernel.Root
public import Mathlib.Data.Nat.NthRoot.Defs

/-!
# Integer roots by seeded Newton iteration

Mathlib's `Nat.nthRoot` runs Newton's method from the radicand itself, and for a large radicand and
a large degree each of the first steps shrinks the guess by a factor of only `(n - 1) / n`.
`Seeded.newton` starts Mathlib's loop from a power of two read off the radicand's binary
logarithm, which for a positive radicand lies above the root and within a factor of two of it.
Zero and one return themselves for every positive degree, and a radicand below `2 ^ degree` has the
root one, which its binary logarithm tells, so no seed is built or raised to a power that could be
enormous when the degree is large: every power formed has at most about twice as many bits as the
radicand.

The iteration itself is `Kernel.rootGuess`, written for Lean's kernel, which starts from the
leading bits of the root, so that a large degree takes few steps, and its result is checked
(`Kernel.isRoot`) before it is returned; `Seeded.newton` is the answer when the check fails.
Compiled code runs `Leading.newton` instead, the same method on core's binary logarithm,
bisection and Mathlib's loop, through the `@[csimp]` lemma `newton_eq_compiled` of the proof
module: the kernel body reads its bit lengths with operations that are cheap for the kernel and
slow as compiled code. In `FloatLib.Kernels`, `IntegerRoot.root` answers degrees zero and one at
once, uses a native-word square root for degree two, and calls this kernel for every degree from
three. Format-independent exact arithmetic can't depend on the kernels, so it uses this module
itself. Its proof module identifies the result with `Nat.nthRoot`.
-/

@[expose] public section

namespace FloatLib.Numerics.IntegerRoot

namespace Seeded

/--
Floor `degree`-th root of `value` by Mathlib's Newton loop from a seed read off the binary
logarithm, with degree zero returning one as in `Nat.nthRoot`. `newton` falls back on it, and
both are `Nat.nthRoot` (`newton_eq_nthRoot`, `Seeded.newton_eq_nthRoot`).
-/
def newton (degree value : Nat) : Nat :=
  match degree with
  | 0 => 1
  | 1 => value
  | degree + 2 =>
    if value ≤ 1 then value
    else if value.log2 < degree + 2 then 1
    else
      let initial := 2 ^ ((value.log2 + degree + 2) / (degree + 2))
      Nat.nthRoot.go degree value initial initial

end Seeded

namespace Leading

/--
Floor `degree`-th root of `value`, with degree zero returning one as in `Nat.nthRoot`, by Mathlib's
Newton loop from a seed just above the root. The root has at most `width = ⌈bits / degree⌉` bits.
Its leading `lead` bits, as many as the bit length of the degree plus two, are the root of
`value` without its last `degree * (width - lead)` bits, which `bisect` finds one bit at a time,
and the seed is that root plus one, shifted back. From there every step about doubles the number
of correct bits, at every degree. The result is checked with `Kernel.isRoot`, and `Seeded.newton`
is the answer when the check fails. Zero and one return themselves, and a radicand below
`2 ^ degree` returns one, before any power is formed.
-/
def newton (degree value : Nat) : Nat :=
  match degree with
  | 0 => 1
  | 1 => value
  | degree + 2 =>
    if value ≤ 1 then value
    else if value.log2 < degree + 2 then 1
    else
      let width := (value.log2 + degree + 2) / (degree + 2)
      let lead := min width ((degree + 2).log2 + 3)
      let low := width - lead
      let top := value >>> ((degree + 2) * low)
      let high := bisect (fun candidate => decide (candidate ^ (degree + 2) ≤ top)) lead 0
        (1 <<< lead)
      let root := Nat.nthRoot.go degree value (value.log2 + 3) ((high + 1) <<< low)
      if Kernel.isRoot (degree + 2) root value then root else Seeded.newton (degree + 2) value

end Leading

/--
Floor `degree`-th root of `value`, with degree zero returning one as in `Nat.nthRoot`.

Zero and one are answered by `Seeded.newton` at once, so that they return themselves for a
symbolic degree too. A value of at most `degree` bits, below `2 ^ degree`, has the root one. For
a larger value the result is the Newton result of `Kernel.rootGuess` when the check
`Kernel.isRoot` accepts it, which Lean's kernel evaluates with native powers and comparisons, and
`Seeded.newton` otherwise. The check decides, so the result is the floor root whatever the
iteration does.
-/
def newton (degree value : Nat) : Nat :=
  Bool.casesOn (motive := fun _ => Nat) (Nat.ble value 1)
    (Bool.casesOn (motive := fun _ => Nat) (Nat.ble (Kernel.size value) degree)
      ((fun r =>
        Bool.casesOn (motive := fun _ => Nat) (Kernel.isRoot degree r value)
          (Seeded.newton degree value) r)
        (Kernel.rootGuess degree value))
      1)
    (Seeded.newton degree value)

end FloatLib.Numerics.IntegerRoot
