/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

-- architecture: allow-proof-imports
-- `IntegerRoot.newton` has a body for Lean's kernel, and compiled code replaces it by
-- `IntegerRoot.Leading.newton` through the `@[csimp]` lemma `IntegerRoot.newton_eq_compiled`,
-- which is proved in `IntegerRoot.Proof`. Without that import `root` would compile the kernel body.
public import FloatLib.Kernels.FixedWord.IntegerSquareRoot.Runtime
public import FloatLib.Numerics.Exact.IntegerRoot.Proof

/-!
# Integer roots from a seed just above the root

Degrees zero and one are immediate. Degree two uses the native-word and increasing-precision
square-root kernel. From degree three on we use `IntegerRoot.newton`, which starts Newton's method
from the leading bits of the root, just above the root, and not from the entire radicand, and
which compiled code runs as `IntegerRoot.Leading.newton`. The proof module identifies every result
with `Nat.nthRoot`, including its degree-zero convention.
-/

@[expose] public section

namespace FloatLib.Numerics.IntegerRoot

/-- Floor `degree`-th root of `value`, with degree zero returning one as in `Nat.nthRoot`. -/
def root (degree value : Nat) : Nat :=
  match degree with
  | 0 => 1
  | 1 => value
  | 2 => FixedWord.IntegerSquareRoot.sqrtNat value
  | degree + 3 => newton (degree + 3) value

end FloatLib.Numerics.IntegerRoot
