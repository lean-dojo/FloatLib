/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Kernel.Bisection
public import FloatLib.Numerics.Kernel.Bits

/-!
# Integer roots for Lean's kernel: compute by Newton steps, then check

The floor of a `k`-th root is the one number `r` with `r ^ k ≤ n < (r + 1) ^ k`, and the kernel
checks that with two powers and two comparisons (`isRoot`), all native. So a root never has to be
trusted or proved to converge: `rootGuess k n` runs Newton's iteration from a seed just above the
root, with a count of steps taken from the bit length, and the caller checks its result.

From a seed within a factor of two of the root, as a power of two is, the first steps of
Newton's iteration for the `k`-th root shrink the guess by a factor of only about `(k - 1) / k`,
so a large degree would take about `k` steps. The seed therefore comes from the leading bits of
the root, found one bit at a time (`bisect`) on the leading bits of `n`, as many as the bit length
of `k` plus two. The seed lies above the root: one above it when the root has no more bits than
that, and otherwise within a relative distance below `1 / (2 * k)`, from where every step about
doubles the number of correct bits.

`isqrt n` does both for square roots. It returns the Newton result when `isRoot` accepts it and
core's `Nat.sqrt n` otherwise, so `isqrt n = Nat.sqrt n` holds for every `n` whatever the
iteration does (`isqrt_eq` in `RootProof`), and the kernel takes the checked branch. For a
number of at most 384 bits it first tries `sqrtGuess`, eight Newton steps written out: a step of
the recursion of `rootGuess` costs the kernel about twelve microseconds, a written-out step
about three. `FloatLib.Numerics.IntegerRoot.newton` is defined the same way for every degree.

These functions branch with `Bool.casesOn`, which has compiled code, so they also run compiled.
Compiled code runs the loop of `rootGuess` as the tail-recursive `Compiled.rootSteps`
(`rootGuess_eq_compiled`), since the recursion of `Nat.rec` takes a stack frame per step and the
loop has two more steps than `n` has bits: a root of a number of tens of millions of bits does
not overflow the stack.
-/

@[expose] public section

namespace FloatLib.Numerics.Kernel

/-- Whether `r` is the floor of the `k`-th root of `n`: `r ^ k ≤ n < (r + 1) ^ k`. -/
def isRoot (k r n : Nat) : Bool :=
  Bool.and (Nat.ble (Nat.pow r k) n) (Nat.ble (Nat.succ n) (Nat.pow (Nat.succ r) k))

/--
Newton's iteration for the `k`-th root of `n`: `x ← ((k - 1) * x + n / x ^ (k - 1)) / k` as long
as the value decreases, for at most two more steps than `n` has bits. The root has at most
`width = ⌈bits / k⌉` bits. Its leading `lead` bits, as many as the bit length of `k` plus two,
are the root of `n` without its last `k * (width - lead)` bits, which `bisect` finds one bit at a
time, and the seed is that root plus one, shifted back, which is above the root. The result is
meant to be checked with `isRoot`.
-/
def rootGuess (k n : Nat) : Nat :=
  (fun bits =>
    (fun width =>
      (fun lead =>
        (fun low =>
          Nat.rec (motive := fun _ => Nat → Nat) (fun x => x)
            (fun _ step x =>
              (fun next =>
                Bool.casesOn (motive := fun _ => Nat) (Nat.ble (Nat.succ next) x) x (step next))
                (Nat.div (Nat.add (Nat.mul (Nat.sub k 1) x)
                  (Nat.div n (Nat.pow x (Nat.sub k 1)))) k))
            (Nat.add bits 2)
            (Nat.shiftLeft (Nat.succ ((fun top => bisect
              (fun candidate => Nat.ble (Nat.pow candidate k) top) lead 0)
              (Nat.shiftRight n (Nat.mul k low)))) low))
          (Nat.sub width lead))
        (minNat width (Nat.add (size k) 2)))
      (ceilDiv bits k))
    (size n)

namespace Compiled

/--
At most `steps` steps `x ← ((k - 1) * x + n / x ^ (k - 1)) / k` of Newton's iteration for the
`k`-th root of `n` from `x`, as long as the value decreases: the loop of `rootGuess`, tail
recursive, so that compiled code runs it in constant stack however many bits `n` has.
-/
def rootSteps (k n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | steps + 1, x =>
      let next := Nat.div (Nat.add (Nat.mul (Nat.sub k 1) x)
        (Nat.div n (Nat.pow x (Nat.sub k 1)))) k
      bif Nat.ble (Nat.succ next) x then rootSteps k n steps next else x

/-- `rootGuess` with its loop as `rootSteps` (`rootGuess_eq_compiled`). -/
def rootGuess (k n : Nat) : Nat :=
  (fun bits =>
    (fun width =>
      (fun lead =>
        (fun low =>
          rootSteps k n (Nat.add bits 2)
            (Nat.shiftLeft (Nat.succ ((fun top => bisect
              (fun candidate => Nat.ble (Nat.pow candidate k) top) lead 0)
              (Nat.shiftRight n (Nat.mul k low)))) low))
          (Nat.sub width lead))
        (minNat width (Nat.add (size k) 2)))
      (ceilDiv bits k))
    (size n)

end Compiled

/-- The loop of `rootGuess`, the recursion of `Nat.rec` that Lean's kernel steps through, is
`Compiled.rootSteps`. -/
private theorem rec_eq_rootSteps (k n : Nat) : ∀ steps x : Nat,
    Nat.rec (motive := fun _ => Nat → Nat) (fun x => x)
      (fun _ step x =>
        Bool.casesOn (motive := fun _ => Nat)
          (Nat.ble (Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.sub k 1) x)
            (Nat.div n (Nat.pow x (Nat.sub k 1)))) k)) x) x
          (step (Nat.div (Nat.add (Nat.mul (Nat.sub k 1) x)
            (Nat.div n (Nat.pow x (Nat.sub k 1)))) k)))
      steps x = Compiled.rootSteps k n steps x
  | 0, _ => rfl
  | steps + 1, x => by
      simp only [Compiled.rootSteps]
      cases Nat.ble (Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.sub k 1) x)
        (Nat.div n (Nat.pow x (Nat.sub k 1)))) k)) x
      · rfl
      · exact rec_eq_rootSteps k n steps _

/-- Compiled code runs `rootGuess` as `Compiled.rootGuess`, whose tail-recursive loop needs no
stack frame per step, so a root of a number of any length does not overflow the stack. -/
@[csimp] theorem rootGuess_eq_compiled : @rootGuess = @Compiled.rootGuess := by
  funext k n
  dsimp -iota only [rootGuess, Compiled.rootGuess]
  exact rec_eq_rootSteps k n (Nat.add (size n) 2) _

/--
Eight steps of Newton's iteration for the square root of `n`, a number of `bits` bits, from
`2 ^ ⌈bits / 2⌉`, which is above the root: `x ← min x ((x + n / x) / 2)`, a step that never
increases the value. They are written out, with no recursion, and reach the floor of the root of
a number of up to 384 bits. The result is meant to be checked with `isRoot`.
-/
def sqrtGuess (n bits : Nat) : Nat :=
  (fun step => step (step (step (step (step (step (step (step
      (Nat.shiftLeft 1 (ceilDiv bits 2))))))))))
    (fun x => minNat x (Nat.shiftRight (Nat.add x (Nat.div n x)) 1))

/--
The floor of the square root of `n` (`isqrt_eq`). For `n` of at most 384 bits it is the result of
the eight written-out Newton steps `sqrtGuess` when that passes `isRoot`. Otherwise it is the
result of the full iteration `rootGuess` when that passes `isRoot`, and core's `Nat.sqrt n` when
it does not.
-/
def isqrt (n : Nat) : Nat :=
  (fun general =>
    (fun bits =>
      Bool.casesOn (motive := fun _ => Nat) (Nat.ble bits 384)
        general
        ((fun r => Bool.casesOn (motive := fun _ => Nat) (isRoot 2 r n) general r)
          (sqrtGuess n bits)))
      (size n))
    ((fun r => Bool.casesOn (motive := fun _ => Nat) (isRoot 2 r n) (Nat.sqrt n) r)
      (rootGuess 2 n))

end FloatLib.Numerics.Kernel
