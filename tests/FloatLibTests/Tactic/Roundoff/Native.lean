/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLib.Tactic.Roundoff
public meta import Lean.Elab.Command
public import FloatLib.Floats.Formats.IEEE754
public import FloatLib.Tactic.Roundoff

/-!
# Programs on Lean's native floats, read through their imports

A program on `Float32` or `Float` is observed through `ExecFloat.Binary.ofFloat32` or
`ExecFloat.Binary.ofFloat`, which read the same value as a `Binary32` or `Binary64`. The analysis
moves the import inward by the proved laws of the native operations (addition, subtraction,
multiplication, division, square root, negation, absolute value, the four extrema, the fused
multiply-add, scientific literals, conversions of naturals and integers and the two round
trips), so the statements
are those of the same program on `Binary32` or `Binary64`, about the imports of the inputs.
These checks read the generated statements in the four modes, for a loop and for control flow,
an option, a pair and a `match`, a count of comparisons of stored native values, which is index
data, and the refusal for a host library function with its statement of trust. One check bounds
the cost of the absolute theorem of a sum of sixteen products: its premises are the finiteness of
the partial sums, and two of them are compared with the native arithmetic kept folded, as two
additions at their operands.
-/

@[expose] public section

namespace FloatLibTests.Conformance.IEEE754.RoundoffNative

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

local notation "single " x => (ExecFloat.Binary.ofFloat32 x : Binary32)

local notation "double " x => (ExecFloat.Binary.ofFloat x : Binary64)

local notation "u32" => Model.unitRoundoffAt FloatFormat.binary32

local notation "η32" => Model.underflowErrorAt FloatFormat.binary32

local notation "Ω32" => Model.toReal (Model.posMaxFinite FloatFormat.binary32)

local notation "u64" => Model.unitRoundoffAt FloatFormat.binary64

local notation "η64" => Model.underflowErrorAt FloatFormat.binary64

/-! ## Straight-line arithmetic -/

/-- `a x + y` on native binary32 values. -/
def axpy (a x y : Float32) : Float32 := a * x + y

/-- Forward, mixed. -/
roundoff mixed theorem axpy_mixedError :=
  fun (a x y : Float32) => (single (axpy a x y)).toReal

/-- The statement is that of `a x + y` on `Binary32`: the premises are on the imports of the
inputs and on the real values, and the finiteness of the native result is a conclusion. -/
example (a x y : Float32) (ha : (single a).isFinite = true) (hx : (single x).isFinite = true)
    (hy : (single y).isFinite = true)
    (hproduct : |(single a).toReal * (single x).toReal| ≤ Ω32)
    (hsum : |(single a).toReal * (single x).toReal + (single y).toReal| +
      (u32 * |(single a).toReal * (single x).toReal| + η32) ≤ Ω32) :
    (single (axpy a x y)).isFinite = true ∧
      MixedError (single (axpy a x y)).toReal
        ((single a).toReal * (single x).toReal + (single y).toReal) u32
        ((1 + u32) * (u32 * |(single a).toReal * (single x).toReal| + η32)) :=
  axpy_mixedError a x y ⟨ha, hx, hproduct, hy, hsum⟩

/-- The finiteness of the import is the finiteness test of the native value. -/
example (x : Float32) (hx : x.isFinite = true) : (single x).isFinite = true := by
  rw [ExecFloat.Binary.isFinite_ofFloat32]; exact hx

/-- Forward, absolute. -/
roundoff theorem axpy_error :=
  fun (a x y : Float32) => (single (axpy a x y)).toReal

example (a x y : Float32) :=
  show _ → |(single (axpy a x y)).toReal -
    ((single a).toReal * (single x).toReal + (single y).toReal)| ≤ _ from axpy_error a x y

/-- Closed forward. -/
roundoff closed theorem axpy_closed :=
  fun (a x y : Float32) => (single (axpy a x y)).toReal

example (a x y : Float32)
    (hsum : ((single (a * x)) + (single y)).isFinite = true)
    (hproduct : ((single a) * (single x)).isFinite = true) :
    |(single (axpy a x y)).toReal -
        ((single a).toReal * (single x).toReal + (single y).toReal)| ≤
      |(single a).toReal| * ((1 + u32) ^ 2 - 1) * |(single x).toReal| +
        |(single y).toReal| * u32 + η32 * (1 + u32) :=
  axpy_closed a x y ⟨hsum, hproduct⟩

/-- Backward. -/
roundoff (backward := true) theorem axpy_backward :=
  fun (a x y : Float32) => (single (axpy a x y)).toReal

example (a x y : Float32)
    (hsum : ((single (a * x)) + (single y)).isFinite = true)
    (hproduct : ((single a) * (single x)).isFinite = true) :
    ∃ δa δy, |δa| ≤ (1 + u32) ^ 2 - 1 ∧ |δy| ≤ u32 ∧
      |(single (axpy a x y)).toReal -
        ((single a).toReal * (1 + δa) * (single x).toReal + (single y).toReal * (1 + δy))| ≤
        η32 * (1 + u32) :=
  axpy_backward a x y ⟨hsum, hproduct⟩

/-- A norm on native binary64 values: square root, and the unit roundoff of binary64. -/
def norm (x y : Float) : Float := (x * x + y * y).sqrt

/-- Forward, mixed, for binary64. -/
roundoff mixed theorem norm_mixedError :=
  fun (x y : Float) => (double (norm x y)).toReal

example (x y : Float) :=
  show _ → _ ∧ MixedError _
    (√((double x).toReal * (double x).toReal + (double y).toReal * (double y).toReal)) _ _ from
    norm_mixedError x y

/-- Negation is exact, and a literal is the value it names. -/
def negated (x : Float32) : Float32 := -x * 3

/-- One rounding, of the product. -/
roundoff mixed theorem negated_mixedError :=
  fun (x : Float32) => (single (negated x)).toReal

example (x : Float32) :=
  show _ → _ ∧ MixedError _ (-(single x).toReal * 3) u32 η32 from negated_mixedError x

/-! ## Loops and control flow -/

/-- A native dot product. -/
def dot {n : Nat} (x y : Fin n → Float32) : Float32 :=
  Fin.foldl n (fun s j => s + x j * y j) 0

/-- Forward, mixed: the fold statement of the same loop on `Binary32`, started at exact zero. -/
roundoff mixed theorem dot_mixedError :=
  fun {n : Nat} (x y : Fin n → Float32) => (single (dot x y)).toReal

example {n : Nat} (x y : Fin n → Float32) :=
  show _ → _ ∧ MixedError _ (List.foldl
    (fun reference j => reference + (single (x j)).toReal * (single (y j)).toReal) 0
    (List.finRange n)) _ _ from dot_mixedError x y

/-- Closed forward for the native loop. -/
roundoff closed theorem dot_closed :=
  fun {n : Nat} (x y : Fin n → Float32) => (single (dot x y)).toReal

/-- A branch on a native comparison, kept as the program's choice. -/
def relu (x : Float32) : Float32 := if x > 0 then x * x else 0

/-- The reference and the budgets branch on the native test. -/
roundoff mixed theorem relu_mixedError :=
  fun (x : Float32) => (single (relu x)).toReal

example (x : Float32) :=
  show _ → _ ∧ MixedError _ (if x > 0 then (single x).toReal * (single x).toReal else 0)
    (if x > 0 then u32 else 0) (if x > 0 then η32 else 0) from relu_mixedError x

/-- A match on a size around native arithmetic. -/
def head : (n : Nat) → (Fin n → Float32) → Float32 → Float32
  | 0, _, d => d
  | _ + 1, x, d => x 0 * d

/-- The alternatives of the match, each through the import. -/
roundoff mixed theorem head_mixedError :=
  fun (n : Nat) (x : Fin n → Float32) (d : Float32) => (single (head n x d)).toReal

example (n : Nat) (x : Fin (n + 1) → Float32) (d : Float32)
    (hx : (single (x 0)).isFinite = true) (hd : (single d).isFinite = true)
    (hrange : |(single (x 0)).toReal * (single d).toReal| ≤ Ω32) :
    (single (head (n + 1) x d)).isFinite = true ∧
      MixedError (single (head (n + 1) x d)).toReal ((single (x 0)).toReal * (single d).toReal)
        u32 η32 :=
  head_mixedError (n + 1) x d ⟨hd, hx, hrange⟩

/-- A value exported to the native carrier and imported again is the value. -/
def roundTrip (x y : Binary32) : Float32 :=
  ExecFloat.Binary.toFloat32 x * ExecFloat.Binary.toFloat32 y

/-- The round trip is exact: one rounding, of the product. -/
roundoff mixed theorem roundTrip_mixedError :=
  fun (x y : Binary32) => (single (roundTrip x y)).toReal

example (x y : Binary32) :=
  show _ → _ ∧ MixedError _ (x.toReal * y.toReal) u32 η32 from roundTrip_mixedError x y

/-! ## Counts of comparisons

Lean's `<`, `≤` and `==` on native values are the comparisons of the imports, so a count of
their tests on stored values is index data, as it is for configured values, and its conversion
to a float is C's `(float) n` of that count.
-/

/-- The number of entries equal to the largest one, which a selection finds. -/
def tiesOfMax {n : Nat} (x : Fin (n + 1) → Float32) : Float32 :=
  let m := Fin.foldl (n + 1) (fun m j => if m < x j then x j else m) (x 0)
  Float32.ofNat ((List.finRange (n + 1)).countP fun j => x j == m)

/-- The reference is the count itself, as a real. -/
roundoff mixed theorem tiesOfMax_mixedError :=
  fun (n : Nat) (x : Fin (n + 1) → Float32) => (single (tiesOfMax x)).toReal

example (n : Nat) (x : Fin (n + 1) → Float32) :=
  show _ → _ ∧ MixedError (single (tiesOfMax x)).toReal
    (((List.finRange (n + 1)).countP fun j =>
      x j == Fin.foldl (n + 1) (fun m j => if m < x j then x j else m) (x 0) : Nat) : ℝ) u32 0 from
    tiesOfMax_mixedError n x

/-- The number of binary64 entries at most `m`. -/
def atMost {n : Nat} (x : Fin n → Float) (m : Float) : Float :=
  Float.ofNat ((List.finRange n).countP fun j => decide (x j ≤ m))

roundoff mixed theorem atMost_mixedError :=
  fun (n : Nat) (x : Fin n → Float) (m : Float) => (double (atMost x m)).toReal

/-- A count of tests of computed values would keep rounded products in the reference. -/
def belowSquares {n : Nat} (x : Fin n → Float32) (m : Float32) : Float32 :=
  Float32.ofNat ((List.finRange n).countP fun j => decide (x j * x j < m))

/--
error: roundoff: ↑(List.countP (fun j => decide (x j * x j < m)) (List.finRange n)) casts an
integer computed from real or floating-point values, so the reference would keep them; compute it
from index data
-/
#guard_msgs (whitespace := lax) in
roundoff mixed theorem belowSquares_mixedError :=
  fun (n : Nat) (x : Fin n → Float32) (m : Float32) => (single (belowSquares x m)).toReal

/-! ## Absolute value, extrema and the fused multiply-add

Lean defines these operations of the native types through its logical model, and each imports as
the configured operation on the imports: the absolute value and the four extrema for every input,
the fused multiply-add for inputs with finite imports. The statements are those of the same
programs on `Binary32` and `Binary64`.
-/

/-- `|x y|`. -/
def magnitude (x y : Float32) : Float32 := Float32.abs (x * y)

roundoff mixed theorem magnitude_mixedError :=
  fun (x y : Float32) => (single (magnitude x y)).toReal

example (x y : Float32) (hx : (single x).isFinite = true) (hy : (single y).isFinite = true)
    (hrange : |(single x).toReal * (single y).toReal| ≤ Ω32) :
    (single (magnitude x y)).isFinite = true ∧
      MixedError (single (magnitude x y)).toReal |(single x).toReal * (single y).toReal| u32 η32 :=
  magnitude_mixedError x y ⟨hx, hy, hrange⟩

/-- The larger of a product and its second factor. -/
def larger (x y : Float32) : Float32 := Float32.maximum (x * y) y

/-- A selection rounds nothing: the bound is the larger of the operands' bounds. -/
roundoff mixed theorem larger_mixedError := fun (x y : Float32) => (single (larger x y)).toReal

example (x y : Float32) (hx : (single x).isFinite = true) (hy : (single y).isFinite = true)
    (hrange : |(single x).toReal * (single y).toReal| ≤ Ω32) :
    (single (larger x y)).isFinite = true ∧
      MixedError (single (larger x y)).toReal
        (max ((single x).toReal * (single y).toReal) (single y).toReal) 0
        (max (u32 * |(single x).toReal * (single y).toReal| + η32) 0) :=
  larger_mixedError x y ⟨hx, hy, hrange⟩

/-- `max` and `min` of the native types are `maximum` and `minimum`. -/
def clamp (x lo hi : Float) : Float := min (max (x * x) lo) hi

roundoff mixed theorem clamp_mixedError :=
  fun (x lo hi : Float) => (double (clamp x lo hi)).toReal

example (x lo hi : Float) :=
  show _ → _ ∧ MixedError (double (clamp x lo hi)).toReal
      (min (max ((double x).toReal * (double x).toReal) (double lo).toReal) (double hi).toReal)
      _ _ from
    clamp_mixedError x lo hi

/-- The smaller of two values by the operation that ignores a NaN operand. -/
def smallerNumber (x y : Float32) : Float32 := Float32.minimumNumber (x * y) y

roundoff mixed theorem smallerNumber_mixedError :=
  fun (x y : Float32) => (single (smallerNumber x y)).toReal

example (x y : Float32) :=
  show _ → _ ∧ MixedError (single (smallerNumber x y)).toReal
      (min ((single x).toReal * (single y).toReal) (single y).toReal) 0 _ from
    smallerNumber_mixedError x y

/-- A native fused multiply-add. -/
def fused (x y z : Float32) : Float32 := Float32.fma x y z

/-- It rounds the exact `x y + z` once. -/
roundoff mixed theorem fused_mixedError :=
  fun (x y z : Float32) => (single (fused x y z)).toReal

example (x y z : Float32) (hx : (single x).isFinite = true) (hy : (single y).isFinite = true)
    (hz : (single z).isFinite = true)
    (hrange : |(single x).toReal * (single y).toReal + (single z).toReal| ≤ Ω32) :
    (single (fused x y z)).isFinite = true ∧
      MixedError (single (fused x y z)).toReal
        ((single x).toReal * (single y).toReal + (single z).toReal) u32 η32 :=
  fused_mixedError x y z ⟨hx, hy, hz, hrange⟩

/-- The rules behind these statements, as a caller may apply them: the import of the native
operation has the real value of the configured one, for every input of an extremum and for
finite imports of a fused multiply-add. -/
example (x y z : Float32) (hx : (single x).isFinite = true) (hy : (single y).isFinite = true)
    (hz : (single z).isFinite = true) :
    (single (Float32.maximum x y)).toReal =
        (ExecFloat.Binary.maximum (single x) (single y)).toReal ∧
      (single (Float32.abs x)).toReal = (ExecFloat.Binary.abs (single x)).toReal ∧
      (single (Float32.fma x y z)).toReal =
        (ExecFloat.Binary.fma (single x) (single y) (single z)).toReal :=
  ⟨ExecFloat.Binary.toReal_ofFloat32_maximum x y, ExecFloat.Binary.toReal_ofFloat32_abs x,
    ExecFloat.Binary.toReal_ofFloat32_fma hx hy hz⟩

/-! ## Options, pairs and integers

A structural function of Lean's library, such as `Option.getD` or the projection of a pair, says
nothing about a carrier, so it is opened under an import as it is for a configured type. An
operation of the native carrier is not.
-/

/-- An optional value with a default. -/
def defaulted (x : Float32) : Float32 := (some (x * x)).getD 0

roundoff mixed theorem defaulted_mixedError :=
  fun (x : Float32) => (single (defaulted x)).toReal

example (x : Float32) (hx : (single x).isFinite = true)
    (hrange : |(single x).toReal * (single x).toReal| ≤ Ω32) :
    (single (defaulted x)).isFinite = true ∧
      MixedError (single (defaulted x)).toReal ((single x).toReal * (single x).toReal) u32 η32 :=
  defaulted_mixedError x ⟨hx, hrange⟩

/-- A `match` on an optional native value: each arm is analyzed. -/
def orElse (o : Option Float32) (y : Float32) : Float32 :=
  match o with
  | some v => v * y
  | none => y

roundoff mixed theorem orElse_mixedError :=
  fun (o : Option Float32) (y : Float32) => (single (orElse o y)).toReal

example (v y : Float32) (hv : (single v).isFinite = true) (hy : (single y).isFinite = true)
    (hrange : |(single v).toReal * (single y).toReal| ≤ Ω32) :
    (single (orElse (some v) y)).isFinite = true :=
  (orElse_mixedError (some v) y ⟨hv, hy, hrange⟩).1

/-- A definition that returns a pair. -/
def squareAndDouble (x : Float32) : Float32 × Float32 := (x * x, x + x)

/-- The product of its two fields. -/
def fields (x : Float32) : Float32 := (squareAndDouble x).1 * (squareAndDouble x).2

roundoff mixed theorem fields_mixedError := fun (x : Float32) => (single (fields x)).toReal

/-- The fields are read as the computations they select, and their finiteness is derived from
the range conditions: the premises are on the input alone. -/
example (x : Float32) (hx : (single x).isFinite = true)
    (hsquare : |(single x).toReal * (single x).toReal| ≤ Ω32)
    (hdouble : |(single x).toReal + (single x).toReal| ≤ Ω32)
    (hproduct : (1 + (u32 + u32 + u32 * u32)) *
        |(single x).toReal * (single x).toReal * ((single x).toReal + (single x).toReal)| +
          (1 + u32) * η32 * |(single x).toReal + (single x).toReal| ≤ Ω32) :
    (single (fields x)).isFinite = true :=
  (fields_mixedError x ⟨hx, hsquare, hdouble, hproduct⟩).1

/-- A native conversion of an integer is C's `(float) n`. -/
def scaled (n : Int) (x : Float32) : Float32 := Float32.ofInt n * x

roundoff mixed theorem scaled_mixedError :=
  fun (n : Int) (x : Float32) => (single (scaled n x)).toReal

example (n : Int) (x : Float32) :=
  show _ → _ ∧ MixedError (single (scaled n x)).toReal ((n : ℝ) * (single x).toReal) _ η32 from
    scaled_mixedError n x

/-! ## Scientific literals

A scientific literal of a native type imports as the configured literal: the decimal rounded
once to nearest even. So the reference keeps the decimal, the bound counts its rounding, and its
finiteness is derived, as for a program on `Binary32` or `Binary64`.
-/

/-- Half of a value: `0.5` is a binary32 value, so the product has the one rounding. -/
def halved (x : Float32) : Float32 := 0.5 * x

roundoff mixed theorem halved_mixedError := fun (x : Float32) => (single (halved x)).toReal

example (x : Float32) (hx : (single x).isFinite = true)
    (hrange : |0.5 * (single x).toReal| ≤ Ω32) :
    (single (halved x)).isFinite = true ∧
      MixedError (single (halved x)).toReal (0.5 * (single x).toReal) u32 η32 :=
  halved_mixedError x ⟨hx, hrange⟩

/-- A tenth of a value on binary64: `0.1` is rounded, and the bound counts that rounding. -/
def tenth (x : Float) : Float := 0.1 * x

roundoff mixed theorem tenth_mixedError := fun (x : Float) => (double (tenth x)).toReal

example (x : Float) :=
  show _ → _ ∧ MixedError (double (tenth x)).toReal (0.1 * (double x).toReal)
      ((1 + u64) * u64 + u64) _ from
    tenth_mixedError x

/-- The rule behind them: the import of the native literal is the configured literal. -/
example : (single (0.1 : Float32)).toReal = ((0.1 : Binary32)).toReal :=
  ExecFloat.Binary.toReal_ofFloat32_ofScientific 1 true 1

/-! ## The cost of a sum of products -/

/-- The sum of the products of sixteen pairs. -/
def dot16 (x y : Fin 16 → Float32) : Float32 :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 + x 5 * y 5 + x 6 * y 6 + x 7 * y 7 +
    x 8 * y 8 + x 9 * y 9 + x 10 * y 10 + x 11 * y 11 + x 12 * y 12 + x 13 * y 13 +
    x 14 * y 14 + x 15 * y 15

open Lean Elab Command in
-- The absolute analysis stays within a budget that unfolding the native arithmetic of two
-- partial sums for each comparison exceeds twice.
run_cmd do
  let start ← IO.getNumHeartbeats
  elabCommand (← `(command| roundoff theorem $(mkIdent `dot16_error) :=
    fun (x y : Fin 16 → Float32) => (single (dot16 x y)).toReal))
  let used := ((← IO.getNumHeartbeats) - start) / 1000
  if used > 33000 then throwError "dot16_error used {used} heartbeats"

/-! ## Refusals -/

/-- A host library function. -/
def hostExp (x : Float32) : Float32 := Float32.exp x * x

-- The elementary functions of the native carriers are host library calls with no rounding
-- guarantee, so no law reads them through the import; the refusal says so.
/--
error: roundoff: no numerical rule for the native operation `Float32.exp` in `x.exp`: no proved law
reads it through its import. The arithmetic of the native carriers follows Lean's logical model,
which the compiled code is trusted to match, and their elementary functions are host library calls
with no rounding guarantee (TRUST.md).
-/
#guard_msgs (whitespace := lax) in
roundoff mixed theorem hostExp_mixedError :=
  fun (x : Float32) => (single (hostExp x)).toReal

/-! ## Downstream format bounds -/

/-- The smallest normal binary32 value is two to its minimum normal exponent. This is
TorchLean's field calculation with the public `Model.pow2_eq_two_pow` equation. -/
private theorem torch_minNormal_binary32 :
    Model.toReal (Model.ofFields FloatFormat.binary32 false 1 0) =
      2 ^ FloatFormat.binary32.minNormalExponent := by
  rw [Model.toReal_ofFields_normal _ _ _ _ (by decide) (by decide) (by decide)]
  have hfrac : FloatFormat.binary32.fracWidth = 23 := rfl
  have hbias : FloatFormat.binary32.exponentBias = 127 := rfl
  norm_num [hfrac, hbias, FloatFormat.minNormalExponent, Model.pow2_eq_two_pow, Formats.Flocq.bpow,
    FloatLib.Numerics.binaryRadix, FloatLib.Numerics.Radix.toReal]

/-- Two to the hundredth power fits below the largest finite binary32 value. TorchLean's
online-softmax bound uses the public `Model.pow2_eq_two_pow` equation here too. -/
private theorem torch_maxFinite_binary32 : (2 : ℝ) ^ 100 ≤
    Model.toReal (Model.posMaxFinite FloatFormat.binary32) := by
  rw [Model.toReal_posMaxFinite]
  have hexp : FloatFormat.binary32.maxFiniteExpField = 254 := by decide
  have hmask : FloatFormat.binary32.fracMaskNat = 8388607 := by decide
  have hfrac : FloatFormat.binary32.fracWidth = 23 := rfl
  have hbias : FloatFormat.binary32.exponentBias = 127 := rfl
  have henc : FloatFormat.binary32.encoding = FloatFormat.Encoding.ieee := rfl
  norm_num [hfrac, hbias, henc, Model.bpow, FloatFormat.maxNormalExponent,
    FloatFormat.maxFiniteFracField, Model.pow2_eq_two_pow, hexp, hmask, Formats.Flocq.bpow,
    FloatLib.Numerics.binaryRadix, FloatLib.Numerics.Radix.toReal]

end FloatLibTests.Conformance.IEEE754.RoundoffNative
