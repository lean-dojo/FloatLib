/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Kernel.Bits.Proof.Arithmetic
public import FloatLib.Numerics.Kernel.ZProof -- shake: keep (public reexport)

/-!
# From the kernel's function forms to the notation of the library

A definition written for Lean's kernel applies the fast operations as functions (`Nat.add a b`,
`Nat.shiftLeft a b`, `Nat.ble a b`) and branches with `Bool.casesOn`. `kernel_notation` rewrites
a goal about such a definition into the notation that `omega` and the arithmetic lemmas work
on: `a + b`, `a * 2 ^ b`, `a ≤ b`, `if … then … else …`. It uses the core arithmetic equations,
`nat_div_eq` and `nat_mod_eq` for division and remainder, and `Z.casesOn_eq_ite` for branches.
Shifts written `a <<< b` or `a >>> b` also become multiplication or division by `2 ^ b`.
`singleBit_eq_two_pow`, `lowBits_eq`, `minNat_eq` and `maxNat_eq` handle the kernel helpers.
-/

public meta section

namespace FloatLib.Numerics.Kernel

/--
`kernel_notation` rewrites the goal from the kernel's function forms (`Nat.add a b`,
`Nat.shiftLeft a b`, `Bool.casesOn`, `Nat.ble`, …) into the notation of the library (`a + b`,
`a * 2 ^ b`, `if … then … else …`, `a ≤ b`, …), on which `omega` and the arithmetic lemmas work.
It rewrites `singleBit k` to `2 ^ k`, expands `lowBits`, `minNat` and `maxNat`, and turns
`a <<< b` and `a >>> b` into multiplication and division by `2 ^ b`, respectively.
-/
macro (name := kernelNotation) "kernel_notation" : tactic =>
  `(tactic| simp only [(FloatLib.Numerics.Kernel.Z.casesOn_eq_ite Iff.rfl),
    Nat.add_eq, Nat.sub_eq, Nat.mul_eq,
    FloatLib.Numerics.Kernel.nat_div_eq, FloatLib.Numerics.Kernel.nat_mod_eq,
    Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow,
    Nat.succ_eq_add_one, Nat.land_eq, Nat.lor_eq, Nat.xor_eq, Nat.ble_eq, Nat.beq_eq,
    FloatLib.Numerics.Kernel.singleBit_eq_two_pow,
    FloatLib.Numerics.Kernel.lowBits_eq, FloatLib.Numerics.Kernel.minNat_eq,
    FloatLib.Numerics.Kernel.maxNat_eq, Nat.one_mul])

end FloatLib.Numerics.Kernel
