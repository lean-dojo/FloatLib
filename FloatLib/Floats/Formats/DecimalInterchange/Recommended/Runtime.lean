/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.DecimalInterchange.Arithmetic.Runtime
public import FloatLib.Floats.Formats.DecimalInterchange.Comparison.Runtime
public import FloatLib.Floats.Formats.DecimalInterchange.TotalOrder.Runtime
public meta import FloatLib.Tactic.IEEENames

/-!
# Quantum, minimum and maximum, and NaN payloads of decimal data

Three groups of operations of IEEE 754-2019 on decimal data, for every `Format`. The text of the
standard is not public. Names and clause numbers are those of the operation table of
ISO/IEC 9899:2024 (C23, working draft N3220) Annex F, Table F.2, and of the 754 working group's
list of changes from 754-2008
(<https://grouper.ieee.org/groups/msc/ANSI_IEEE-Std-754-2019/background/>).

`quantum` (§5.3.2, new in 2019; C23 `quantumdN`, N3220 7.12.15.3) is the quantum of a finite
datum, `1 × 10 ^ q` for the quantum exponent `q`. An infinity gives `+∞`, and a NaN is
propagated as a quiet NaN.

The eight minimum and maximum operations of §9.6 (C23 `fminimum` to `fmaximum_mag_num`, N3220
7.12.12.4 to 7.12.12.11 and F.10.9.4, F.10.9.5) are the instances of `extremum`, which has three
Boolean parameters: whether the larger operand is selected, whether the operands are compared
by magnitude, and whether a number is preferred to a NaN.

* Two operands that are not NaNs are compared by value, and the smaller or the larger one is
  delivered as it is, with its quantum. Operands of equal value are ordered by `totalOrder`:
  `-0` is below `+0`, and of two members of one cohort the positive one with the smaller
  exponent is the smaller. The standard leaves the choice between equal operands of one sign
  free. This is the choice of Cowlishaw's General Decimal Arithmetic Specification 1.70 (`max`
  and `min`, pages 31 and 32), which makes the operations commutative.
* By magnitude, the operand of smaller or larger absolute value is selected, and operands of
  equal magnitude fall back to the comparison by value.
* A NaN operand gives a quiet NaN, the first one of two. When a number is preferred, one NaN
  operand gives the other operand, and two NaN operands give a quiet NaN.
* `invalid` is raised exactly when an operand is a signaling NaN, also when the other operand
  supplies the result. No other flag is raised.

`getPayload`, `setPayload` and `setPayloadSignaling` (§9.7; C23 `getpayloaddN`, `setpayloaddN`,
`setpayloadsigdN`, N3220 F.10.13.2 to F.10.13.4) read the payload of a NaN as a nonnegative
integral datum, and build the quiet or the signaling NaN with a clear sign and a given payload.
An operand of `getPayload` that is not a NaN gives `-1`. An operand of the two setters that is
not a nonnegative integer below `payloadBound` of the format gives `+0`. Each of these results
has the quantum exponent closest to zero in the range of the format, the preferred exponent zero
of N3220 Table 5.2, so every result is a datum of the format (`getPayload_valid`,
`setPayload_valid`, `setPayloadSignaling_valid`). In a format that has quantum zero
(`Format.HasQuantumZero`, as decimal32, decimal64 and decimal128 do) the integer of `getPayload`
has quantum exponent zero. These three raise no flag.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange
namespace Arithmetic

/--
IEEE 754-2019 §5.3.2 `quantum` (C23 `quantumdN`, N3220 7.12.15.3): `1 × 10 ^ q` for a finite
datum of quantum exponent `q`, `+∞` for an infinity, and a quiet NaN for a NaN, with `invalid`
for a signaling one.
-/
def quantum (f : Format) : Datum → Outcome
  | .nan s t p => nanResult f s p t
  | .infinity _ => { value := .infinity false }
  | .finite _ _ q => { value := .finite false 1 q }

/--
The smaller (`larger := false`) or larger (`larger := true`) of two data that are not NaNs, by
value, and by `totalOrder` when the values are equal.
-/
def selectExtremum (larger : Bool) (x y : Datum) : Datum :=
  match x.compare y with
  | some .lt => if larger then y else x
  | some .gt => if larger then x else y
  | _ => if x.totalOrder y = larger then y else x

/--
The datum of smaller (`larger := false`) or larger (`larger := true`) magnitude of two data
that are not NaNs, and `selectExtremum larger x y` when the magnitudes are equal.
-/
def selectByMagnitude (larger : Bool) (x y : Datum) : Datum :=
  match x.abs.compare y.abs with
  | some .lt => if larger then y else x
  | some .gt => if larger then x else y
  | _ => selectExtremum larger x y

/--
The minimum and maximum operations of IEEE 754-2019 §9.6 as one selection. `larger` selects the
larger operand, `magnitude` compares by absolute value, and `number` prefers a number to a NaN.
See the module documentation for equal operands, NaNs and the `invalid` flag.
-/
def extremum (f : Format) (larger magnitude number : Bool) : Datum → Datum → Outcome
  | .nan s t p, .nan _ u _ => nanResult f s p (t || u)
  | .nan s t p, y => if number then { value := y, status := { invalid := t } }
      else nanResult f s p t
  | x, .nan s t p => if number then { value := x, status := { invalid := t } }
      else nanResult f s p t
  | x, y => { value := if magnitude then selectByMagnitude larger x y
      else selectExtremum larger x y }

ieee_extrema extremum (f : Format) (x y : Datum) : Outcome :=
  fun larger magnitude number => extremum f larger magnitude number x y

end Arithmetic

namespace Datum

/--
The payload that a datum names: its value when it is a nonnegative integer below
`f.payloadBound` with a clear sign, in any member of its cohort. Compiled code decides the zero
coefficients and the exponents out of reach without a power of ten
(`admissiblePayload?_eq_internal`).
-/
def admissiblePayload? (f : Format) : Datum → Option Nat
  | .finite false c (.ofNat k) =>
      if c * 10 ^ k < f.payloadBound then some (c * 10 ^ k) else none
  | .finite false c (.negSucc k) =>
      if c % 10 ^ (k + 1) = 0 ∧ c / 10 ^ (k + 1) < f.payloadBound then
        some (c / 10 ^ (k + 1))
      else none
  | _ => none

/--
`admissiblePayload?` with the powers of ten bounded by the format and the coefficient. A zero
coefficient with a clear sign names the payload zero at every quantum exponent. A nonzero one names
none at a quantum exponent of `3 * f.declets` or more, where the value reaches `f.payloadBound`,
nor at `-(k + 1)` when `c.log2 ≤ k`, where the value is below one. A datum with a set sign, a
negative zero included, names none.
-/
def Internal.admissiblePayload? (f : Format) : Datum → Option Nat
  | .finite false c (.ofNat k) =>
      if c = 0 then some 0
      else if 3 * f.declets ≤ k then none
      else if c * 10 ^ k < f.payloadBound then some (c * 10 ^ k) else none
  | .finite false c (.negSucc k) =>
      if c = 0 then some 0
      else if c.log2 ≤ k then none
      else if c % 10 ^ (k + 1) = 0 ∧ c / 10 ^ (k + 1) < f.payloadBound then
        some (c / 10 ^ (k + 1))
      else none
  | _ => none

/-- The compiler evaluates `admissiblePayload?` with the powers of ten bounded by the format and
the coefficient: the two definitions are equal. -/
@[csimp] theorem admissiblePayload?_eq_internal :
    @admissiblePayload? = @Internal.admissiblePayload? := by
  funext f x
  rcases x with ⟨_ | _, c, k | k⟩ | s | ⟨s, t, p⟩ <;> try rfl
  · by_cases hc : c = 0
    · simp [admissiblePayload?, Internal.admissiblePayload?, hc, f.payloadBound_pos]
    · by_cases hk : 3 * f.declets ≤ k
      · have hbound : f.payloadBound ≤ c * 10 ^ k := calc
          f.payloadBound = 10 ^ (3 * f.declets) := by
            rw [Format.payloadBound, pow_mul, show (10 : Nat) ^ 3 = 1000 from rfl]
          _ ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) hk
          _ ≤ c * 10 ^ k := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hc)
        simp [admissiblePayload?, Internal.admissiblePayload?, hc, hk, hbound]
      · simp [admissiblePayload?, Internal.admissiblePayload?, hc, hk]
  · by_cases hc : c = 0
    · simp [admissiblePayload?, Internal.admissiblePayload?, hc, f.payloadBound_pos]
    · by_cases hk : c.log2 ≤ k
      · have hlt : c < 10 ^ (k + 1) :=
          ((Nat.log2_lt hc).mp (Nat.lt_succ_of_le hk)).trans_le
            (Nat.pow_le_pow_left (by decide) _)
        simp [admissiblePayload?, Internal.admissiblePayload?, hc, hk, Nat.mod_eq_of_lt hlt]
      · simp [admissiblePayload?, Internal.admissiblePayload?, hc, hk]

/--
IEEE 754-2019 §9.7 `getPayload` (C23 `getpayloaddN`, N3220 F.10.13.2): the payload of a quiet or
signaling NaN as a nonnegative integer, and `-1` for a datum that is not a NaN, as a datum of the
format `f` (`getPayload_valid`). The integer has the quantum exponent closest to zero that
represents it in the format, the preferred exponent zero of N3220 Table 5.2: zero in a format
that has quantum zero (`getPayload_nan`, `getPayload_of_isNaN_eq_false`), and in a layout whose
quantum exponents are `-192` to `-1` the payload one is `10E-1`. In a layout whose quantum
exponents cannot represent the integer at all (all of them above zero, or all below `-1` with a
payload that has too many digits) the integer is rounded to nearest, ties to even, into the
format. No flag is raised.
-/
def getPayload (f : Format) : Datum → Datum
  | .nan _ _ p => (projectMagnitude f .nearest false p 0).value
  | _ => (projectMagnitude f .nearest true 1 0).value

/--
IEEE 754-2019 §9.7 `setPayload` (C23 `setpayloaddN`, N3220 F.10.13.3): the quiet NaN with a
clear sign and the payload that the operand names, and `+0` when it names none
(`admissiblePayload?`), with the quantum exponent zero brought into the range of the format. No
flag is raised.
-/
def setPayload (f : Format) (x : Datum) : Datum :=
  match x.admissiblePayload? f with
  | some n => .nan false false n
  | none => .finite false 0 (max f.minQuantum (min 0 f.maxQuantum))

/--
IEEE 754-2019 §9.7 `setPayloadSignaling` (C23 `setpayloadsigdN`, N3220 F.10.13.4): the
signaling NaN with a clear sign and the payload that the operand names, and `+0` when it names
none (`admissiblePayload?`), with the quantum exponent zero brought into the range of the
format. No flag is raised.
-/
def setPayloadSignaling (f : Format) (x : Datum) : Datum :=
  match x.admissiblePayload? f with
  | some n => .nan false true n
  | none => .finite false 0 (max f.minQuantum (min 0 f.maxQuantum))

end Datum
end FloatLib.Floats.Formats.DecimalInterchange
