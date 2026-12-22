/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLibHardware.Conversion
public import FloatLibHardware.Policies
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Runtime
public import FloatLib.Floats.Formats.BinaryInterchange.Operations.Classification.Runtime
public import AArch64Float.Policy
public import IEEEFloat.Ref.Generic

/-!
# When two arithmetic results agree

`Agrees` compares a result of lean-hardware-float (a word and its flags) with a FloatLib operation
(an `IEEEOutcome` for each rounding mode). The words are equal unless both are NaNs, and the five
IEEE flags are equal. NaN words are left out because each architecture has its own rules for them:

* SSE returns the first NaN operand, quieted. x87 prefers a quiet NaN and then the larger
  significand. The default NaN of both has its sign bit set;
* AArch64 returns the first signaling NaN operand, else the first quiet one, quieted (its default
  NaN instead when `FPCR.DN` is set), and the default NaN has a clear sign bit. For `fma` it
  looks at the addend first;
* FloatLib selects a NaN operand by its own `chooseNaN2` and `chooseNaN3`, and its default NaN is
  `canonicalNaN`, with a clear sign bit.

Both libraries raise underflow for a tiny and inexact result. FloatLib detects tininess after
rounding, as x86 does, and AArch64 detects it before rounding. A magnitude is below the smallest
normal number exactly when its truncation is, and inexactness does not depend on the direction, so
the underflow flag of AArch64 in any mode is FloatLib's underflow flag in the mode `towardZero`
(`underflowMode`).

`hardwareMode?` gives the lean-hardware-float mode of a FloatLib mode. Rounding away from zero has
none, and round to odd of lean-hardware-float is not a FloatLib mode.

`Operations` is a table of the six arithmetic operations on the words of one format, in one mode,
and `OperationsAgree` says that such a table agrees with FloatLib.
-/

@[expose] public section

namespace FloatLib.HardwareFloat

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model (IEEERoundingMode IEEEOutcome)

/-- The lean-hardware-float rounding mode with the direction of a FloatLib mode, if it has one. -/
def hardwareMode? : IEEERoundingMode → Option IEEEFloat.RoundingMode
  | .nearest => some .nearestEven
  | .nearestAway => some .nearestAway
  | .towardZero => some .towardZero
  | .up => some .up
  | .down => some .down
  | .away => none

/-- The FloatLib mode of an AArch64 `FPCR.RMode` setting. -/
def modeOfRMode : AArch64Float.RMode → IEEERoundingMode
  | .rn => .nearest
  | .rp => .up
  | .rm => .down
  | .rz => .towardZero

/-- The two libraries read an `FPCR.RMode` setting as the same direction. -/
theorem hardwareMode?_modeOfRMode (r : AArch64Float.RMode) :
    hardwareMode? (modeOfRMode r) = some r.toMode := by
  cases r <;> rfl

/-- The mode in which FloatLib's underflow flag follows the tininess rule `t` of mode `mode`. -/
def underflowMode (t : IEEEFloat.Tininess) (mode : IEEERoundingMode) : IEEERoundingMode :=
  match t with
  | .afterRounding => mode
  | .beforeRounding => .towardZero

variable {fmt : FloatFormat}

/--
A result `r` of lean-hardware-float agrees with the FloatLib operation `op` in mode `mode`, with
underflow detected by the rule `t`: the words are equal or both NaNs, and the flags are equal.
-/
structure Agrees (t : IEEEFloat.Tininess) (mode : IEEERoundingMode)
    (r : IEEEFloat.Bits (hardwareFormat fmt) × IEEEFloat.Flags)
    (op : IEEERoundingMode → IEEEOutcome fmt) : Prop where
  /-- Both results are NaNs or neither is. -/
  isNaN : r.1.isNaN = Model.isNaN (op mode).value
  /-- A result that is not a NaN has the same word. -/
  word : Model.isNaN (op mode).value = false → r.1 = toHardware (op mode).value
  /-- The invalid-operation flags are equal. -/
  invalid : r.2.invalid = (op mode).status.invalid
  /-- The zero-divide flags are equal. -/
  divideByZero : r.2.divByZero = (op mode).status.divideByZero
  /-- The overflow flags are equal. -/
  overflow : r.2.overflow = (op mode).status.overflow
  /-- The underflow flags are equal, under the tininess rule `t`. -/
  underflow : r.2.underflow = (op (underflowMode t mode)).status.underflow
  /-- The precision flag is FloatLib's inexact flag. -/
  inexact : r.2.precision = (op mode).status.inexact

instance (t : IEEEFloat.Tininess) (mode : IEEERoundingMode)
    (r : IEEEFloat.Bits (hardwareFormat fmt) × IEEEFloat.Flags)
    (op : IEEERoundingMode → IEEEOutcome fmt) : Decidable (Agrees t mode r op) :=
  decidable_of_iff
    (r.1.isNaN = Model.isNaN (op mode).value ∧
      (Model.isNaN (op mode).value = false → r.1 = toHardware (op mode).value) ∧
      r.2.invalid = (op mode).status.invalid ∧
      r.2.divByZero = (op mode).status.divideByZero ∧
      r.2.overflow = (op mode).status.overflow ∧
      r.2.underflow = (op (underflowMode t mode)).status.underflow ∧
      r.2.precision = (op mode).status.inexact)
    ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩,
      fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

/-- The product of `x` and `y` is the invalid `0 × ∞`. -/
def zeroTimesInfinity (x y : Model fmt) : Bool :=
  Model.isZero x && Model.isInfinite y || Model.isInfinite x && Model.isZero y

/--
A result `r` of lean-hardware-float agrees with FloatLib's `fma x y z` in mode `mode`.

IEEE 754 leaves it to the implementation whether `0 × ∞ + c` raises invalid when `c` is a quiet
NaN. FloatLib raises it, and `zeroInfInvalid` says whether the architecture does. If it does not,
then on such operands `r` has no invalid flag, and it agrees with FloatLib once that flag is added.
On all other operands `r` agrees with FloatLib.
-/
def FmaAgrees (t : IEEEFloat.Tininess) (zeroInfInvalid : Bool) (mode : IEEERoundingMode)
    (r : IEEEFloat.Bits (hardwareFormat fmt) × IEEEFloat.Flags) (x y z : Model fmt) : Prop :=
  if (!zeroInfInvalid && zeroTimesInfinity x y && Model.isQNaN z) = true then
    r.2.invalid = false ∧
      Agrees t mode (r.1, { r.2 with invalid := true })
        (fun m => Model.fma x y z (mode := m) (status := true))
  else Agrees t mode r (fun m => Model.fma x y z (mode := m) (status := true))

instance (t : IEEEFloat.Tininess) (zeroInfInvalid : Bool) (mode : IEEERoundingMode)
    (r : IEEEFloat.Bits (hardwareFormat fmt) × IEEEFloat.Flags) (x y z : Model fmt) :
    Decidable (FmaAgrees t zeroInfInvalid mode r x y z) := by
  unfold FmaAgrees; infer_instance

/-- Fused results agree without exception when the product is not `0 × ∞` or the addend is not a
quiet NaN, and on every operand when the architecture raises invalid there. -/
theorem FmaAgrees.agrees {t : IEEEFloat.Tininess} {zeroInfInvalid : Bool} {mode : IEEERoundingMode}
    {r : IEEEFloat.Bits (hardwareFormat fmt) × IEEEFloat.Flags} {x y z : Model fmt}
    (h : FmaAgrees t zeroInfInvalid mode r x y z)
    (hcase : zeroInfInvalid = true ∨ zeroTimesInfinity x y = false ∨ Model.isQNaN z = false) :
    Agrees t mode r (fun m => Model.fma x y z (mode := m) (status := true)) := by
  unfold FmaAgrees at h
  rwa [ite_eq_right (by rcases hcase with h | h | h <;> simp [h])] at h

/-- One arithmetic operation applied to operands of type `α`. -/
inductive Call (α : Type*) where
  /-- The sum `x + y`. -/
  | add (x y : α)
  /-- The difference `x - y`. -/
  | sub (x y : α)
  /-- The product `x * y`. -/
  | mul (x y : α)
  /-- The quotient `x / y`. -/
  | div (x y : α)
  /-- The square root of `x`. -/
  | sqrt (x : α)
  /-- The fused `x * y + z`. -/
  | fma (x y z : α)

namespace Call

/-- Apply `f` to each operand. -/
def map {α β : Type*} (f : α → β) : Call α → Call β
  | add x y => add (f x) (f y)
  | sub x y => sub (f x) (f y)
  | mul x y => mul (f x) (f y)
  | div x y => div (f x) (f y)
  | sqrt x => sqrt (f x)
  | fma x y z => fma (f x) (f y) (f z)

/-- Read each operand with `f`, if `f` reads all of them. -/
def traverse {α β : Type*} (f : α → Option β) : Call α → Option (Call β)
  | add x y => (f x).bind fun x => (f y).map (add x)
  | sub x y => (f x).bind fun x => (f y).map (sub x)
  | mul x y => (f x).bind fun x => (f y).map (mul x)
  | div x y => (f x).bind fun x => (f y).map (div x)
  | sqrt x => (f x).map sqrt
  | fma x y z => (f x).bind fun x => (f y).bind fun y => (f z).map (fma x y)

/-- Reading with `f` and then applying `g` is one reading. -/
theorem traverse_map_comp {α β γ : Type*} (f : α → Option β) (g : β → γ) (call : Call α) :
    call.traverse (fun x => (f x).map g) = (call.traverse f).map (map g) := by
  cases call with
  | sqrt x => simp only [traverse]; cases f x <;> rfl
  | fma x y z => simp only [traverse]; cases f x <;> cases f y <;> cases f z <;> rfl
  | _ x y => simp only [traverse]; cases f x <;> cases f y <;> rfl

/-- FloatLib's result of a call in each mode, with its status. -/
def outcome : Call (Model fmt) → IEEERoundingMode → IEEEOutcome fmt
  | add x y => fun m => Model.add x y (mode := m) (status := true)
  | sub x y => fun m => Model.sub x y (mode := m) (status := true)
  | mul x y => fun m => Model.mul x y (mode := m) (status := true)
  | div x y => fun m => Model.div x y (mode := m) (status := true)
  | sqrt x => fun m => Model.sqrt x (mode := m) (status := true)
  | fma x y z => fun m => Model.fma x y z (mode := m) (status := true)

end Call

/-- A result `r` of lean-hardware-float agrees with FloatLib's result of a call: `FmaAgrees` for a
fused call and `Agrees` for the others. -/
def CallAgrees (t : IEEEFloat.Tininess) (zeroInfInvalid : Bool) (mode : IEEERoundingMode)
    (r : IEEEFloat.Bits (hardwareFormat fmt) × IEEEFloat.Flags) (call : Call (Model fmt)) : Prop :=
  match call with
  | .fma x y z => FmaAgrees t zeroInfInvalid mode r x y z
  | _ => Agrees t mode r call.outcome

instance (t : IEEEFloat.Tininess) (zeroInfInvalid : Bool) (mode : IEEERoundingMode)
    (r : IEEEFloat.Bits (hardwareFormat fmt) × IEEEFloat.Flags) (call : Call (Model fmt)) :
    Decidable (CallAgrees t zeroInfInvalid mode r call) := by
  unfold CallAgrees; split <;> infer_instance

/-- The arithmetic operations of lean-hardware-float on the words of `fmt`, in one mode of one
architecture. -/
structure Operations (fmt : FloatFormat) where
  /-- The sum `a + b`. -/
  add (a b : IEEEFloat.Bits (hardwareFormat fmt)) :
    IEEEFloat.Bits (hardwareFormat fmt) × IEEEFloat.Flags
  /-- The difference `a - b`. -/
  sub (a b : IEEEFloat.Bits (hardwareFormat fmt)) :
    IEEEFloat.Bits (hardwareFormat fmt) × IEEEFloat.Flags
  /-- The product `a * b`. -/
  mul (a b : IEEEFloat.Bits (hardwareFormat fmt)) :
    IEEEFloat.Bits (hardwareFormat fmt) × IEEEFloat.Flags
  /-- The quotient `a / b`. -/
  div (a b : IEEEFloat.Bits (hardwareFormat fmt)) :
    IEEEFloat.Bits (hardwareFormat fmt) × IEEEFloat.Flags
  /-- The square root. -/
  sqrt (a : IEEEFloat.Bits (hardwareFormat fmt)) :
    IEEEFloat.Bits (hardwareFormat fmt) × IEEEFloat.Flags
  /-- The fused `a * b + c`. -/
  fma (a b c : IEEEFloat.Bits (hardwareFormat fmt)) :
    IEEEFloat.Bits (hardwareFormat fmt) × IEEEFloat.Flags

/-- The result of a call, by the operation of the table. -/
def Operations.run (ops : Operations fmt) :
    Call (IEEEFloat.Bits (hardwareFormat fmt)) →
      IEEEFloat.Bits (hardwareFormat fmt) × IEEEFloat.Flags
  | .add a b => ops.add a b
  | .sub a b => ops.sub a b
  | .mul a b => ops.mul a b
  | .div a b => ops.div a b
  | .sqrt a => ops.sqrt a
  | .fma a b c => ops.fma a b c

/-- The specification of lean-hardware-float under a policy, in the format `fmt`. -/
def Operations.ofPolicy (P : IEEEFloat.Policy) (fmt : FloatFormat) (rm : IEEEFloat.RoundingMode) :
    Operations fmt where
  add := IEEEFloat.Spec.add P (hardwareFormat fmt) rm
  sub := IEEEFloat.Spec.sub P (hardwareFormat fmt) rm
  mul := IEEEFloat.Spec.mul P (hardwareFormat fmt) rm
  div := IEEEFloat.Spec.div P (hardwareFormat fmt) rm
  sqrt := IEEEFloat.Spec.sqrt P (hardwareFormat fmt) rm
  fma := IEEEFloat.Spec.fma P (hardwareFormat fmt) rm

/-- The integer implementation of the same operations. It is the one to run where
lean-hardware-float has no compiled version of its own: `Operations.ofPolicy` computes with
rationals. -/
def Operations.reference (P : IEEEFloat.Policy) (fmt : FloatFormat)
    (rm : IEEEFloat.RoundingMode) : Operations fmt where
  add := IEEEFloat.Ref.add P (hardwareFormat fmt) rm
  sub := IEEEFloat.Ref.sub P (hardwareFormat fmt) rm
  mul := IEEEFloat.Ref.mul P (hardwareFormat fmt) rm
  div := IEEEFloat.Ref.div P (hardwareFormat fmt) rm
  sqrt := IEEEFloat.Ref.sqrt P (hardwareFormat fmt) rm
  fma := IEEEFloat.Ref.fma P (hardwareFormat fmt) rm

/-- The integer implementation computes the specification. -/
theorem Operations.reference_eq_ofPolicy {P : IEEEFloat.Policy}
    (hP : Conforms P (hardwareFormat fmt)) (rm : IEEEFloat.RoundingMode) :
    Operations.reference P fmt rm = .ofPolicy P fmt rm := by
  have hnan2 (a b : IEEEFloat.Bits (hardwareFormat fmt)) (hab : P.nan.nan2 a b = none) :
      b.isNaN = false := by
    by_contra hb
    obtain ⟨r, hr, -⟩ := hP.nan2 a b (by simp [Bool.eq_true_of_not_eq_false hb])
    simp [hab] at hr
  have hnan1 (a : IEEEFloat.Bits (hardwareFormat fmt)) (ha : P.nan.nan1 a = none) :
      a.isNaN = false := by
    by_contra hb
    obtain ⟨r, hr, -⟩ := hP.nan1 a (Bool.eq_true_of_not_eq_false hb)
    simp [ha] at hr
  unfold Operations.reference Operations.ofPolicy
  congr 1
  · funext a b; exact IEEEFloat.Ref.add_eq P _ rm a b
  · funext a b; exact IEEEFloat.Ref.sub_eq P _ rm a b
  · funext a b; exact IEEEFloat.Ref.mul_eq P _ rm a b
  · funext a b; exact IEEEFloat.Ref.div_eq P _ rm hnan2 a b
  · funext a; exact IEEEFloat.Ref.sqrt_eq P _ rm hnan1 a
  · funext a b c; exact IEEEFloat.Ref.fma_eq P _ rm a b c

/-- The operations `ops` agree with those of FloatLib in mode `mode`, under the tininess rule `t`.
`zeroInfInvalid` says whether `0 × ∞ + c` with a quiet NaN `c` raises invalid (`FmaAgrees`). -/
structure OperationsAgree (t : IEEEFloat.Tininess) (zeroInfInvalid : Bool) (mode : IEEERoundingMode)
    (ops : Operations fmt) : Prop where
  /-- Sums agree. -/
  add (x y : Model fmt) : Agrees t mode (ops.add (toHardware x) (toHardware y))
    (fun m => Model.add x y (mode := m) (status := true))
  /-- Differences agree. -/
  sub (x y : Model fmt) : Agrees t mode (ops.sub (toHardware x) (toHardware y))
    (fun m => Model.sub x y (mode := m) (status := true))
  /-- Products agree. -/
  mul (x y : Model fmt) : Agrees t mode (ops.mul (toHardware x) (toHardware y))
    (fun m => Model.mul x y (mode := m) (status := true))
  /-- Quotients agree. -/
  div (x y : Model fmt) : Agrees t mode (ops.div (toHardware x) (toHardware y))
    (fun m => Model.div x y (mode := m) (status := true))
  /-- Square roots agree. -/
  sqrt (x : Model fmt) : Agrees t mode (ops.sqrt (toHardware x))
    (fun m => Model.sqrt x (mode := m) (status := true))
  /-- Fused results agree, up to the invalid flag of `0 × ∞` plus a quiet NaN. -/
  fma (x y z : Model fmt) : FmaAgrees t zeroInfInvalid mode
    (ops.fma (toHardware x) (toHardware y) (toHardware z)) x y z

/-- When the operations agree, so does every call. -/
theorem OperationsAgree.call {t : IEEEFloat.Tininess} {zeroInfInvalid : Bool}
    {mode : IEEERoundingMode} {ops : Operations fmt}
    (h : OperationsAgree t zeroInfInvalid mode ops) (call : Call (Model fmt)) :
    CallAgrees t zeroInfInvalid mode (ops.run (call.map toHardware)) call := by
  cases call with
  | add x y => exact h.add x y
  | sub x y => exact h.sub x y
  | mul x y => exact h.mul x y
  | div x y => exact h.div x y
  | sqrt x => exact h.sqrt x
  | fma x y z => exact h.fma x y z

end FloatLib.HardwareFloat
