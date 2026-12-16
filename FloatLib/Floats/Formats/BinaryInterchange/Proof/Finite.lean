/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Constants
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Division
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Multiplication
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.SquareRoot
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Subtraction
public import FloatLib.Floats.Formats.BinaryInterchange.Proof.Core
public import FloatLib.Numerics.Operation.Proof.Finite

/-!
# Finite proof-indexed binary-interchange arithmetic

Here the finite `Model.At` view gets constructors, decoding theorems, directed rounding bounds,
and arithmetic operations. Each arithmetic wrapper contains the corresponding executable result
together with an erased proof of its real index. Rounded arithmetic requires conventional IEEE
descriptors and a finite result.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

open FloatLib.Numerics

namespace At

/-- Regard a finite refinement through the total numerical-value interface. -/
@[inline] def toValue {fmt : FloatFormat} {r : ℝ} (x : At fmt r) :
    AtValue fmt (.finite r) :=
  x

/-- Construct the proof-indexed view of a finite executable float. -/
@[inline] def ofFinite {fmt : FloatFormat} (x : Model fmt)
    (hfinite : isFinite x = true) : At fmt (toReal x) :=
  ⟨x, numericalSystem_represents_of_isFinite x hfinite⟩

/-- The format's policy-aware zero with its exact real interpretation. -/
@[inline] def zero (fmt : FloatFormat) (negative : Bool) : At fmt 0 :=
  ⟨Model.zero fmt negative, by
    apply (represents_iff _ _).2
    exact
      ⟨isFinite_eq_true_of_isZero_eq_true _ (isZero_zero fmt negative),
        toReal_zero fmt negative⟩⟩

/-- Positive one with its exact real interpretation. -/
@[inline] def one (fmt : FloatFormat) : At fmt 1 :=
  ⟨Model.posOne fmt, by simp [represents_iff]⟩

/-- Negative one with its exact real interpretation. -/
@[inline] def negOne (fmt : FloatFormat) : At fmt (-1) :=
  ⟨Model.negOne fmt, by simp [represents_iff]⟩

/-- The bundled executable value represents its real index. -/
theorem represents {fmt : FloatFormat} {r : ℝ} (x : At fmt r) :
    Represents x.val r :=
  x.property

/-- Every proof-indexed executable float is finite. -/
@[simp] theorem isFinite {fmt : FloatFormat} {r : ℝ} (x : At fmt r) :
    Model.isFinite x.val = true :=
  isFinite_of_represents x.property

/-- Decoding a proof-indexed executable float recovers its real index. -/
@[simp] theorem toReal {fmt : FloatFormat} {r : ℝ} (x : At fmt r) :
    Model.toReal x.val = r :=
  toReal_eq_of_represents x.property

/-- The extended-real interpretation of a proof-indexed executable float is its real index. -/
@[simp] theorem toEReal {fmt : FloatFormat} {r : ℝ} (x : At fmt r) :
    Model.toEReal x.val = (r : EReal) := by
  rw [Model.toEReal_eq_coe_toReal_of_isFinite x.val (isFinite x), toReal x]

/-- Downward-rounded addition of represented inputs is a lower bound on their exact sum. -/
theorem toEReal_add_down_le {fmt : FloatFormat} {r s : ℝ}
    (x : At fmt r) (y : At fmt s) (hfmt : fmt.isIEEE = true) :
    Model.toEReal (Model.add x.val y.val (mode := .down)) ≤ ((r + s : ℝ) : EReal) := by
  simpa using
    Model.toEReal_add_down_le x.val y.val hfmt (isFinite x) (isFinite y)

/-- Upward-rounded addition of represented inputs is an upper bound on their exact sum. -/
theorem le_toEReal_add_up {fmt : FloatFormat} {r s : ℝ}
    (x : At fmt r) (y : At fmt s) (hfmt : fmt.isIEEE = true) :
    ((r + s : ℝ) : EReal) ≤ Model.toEReal (Model.add x.val y.val (mode := .up)) := by
  simpa using
    Model.le_toEReal_add_up x.val y.val hfmt (isFinite x) (isFinite y)

/--
Downward-rounded subtraction of represented inputs is a lower bound on their exact difference.
-/
theorem toEReal_sub_down_le {fmt : FloatFormat} {r s : ℝ}
    (x : At fmt r) (y : At fmt s) (hfmt : fmt.isIEEE = true) :
    Model.toEReal (Model.sub x.val y.val (mode := .down)) ≤ ((r - s : ℝ) : EReal) := by
  simpa using
    Model.toEReal_sub_down_le x.val y.val hfmt (isFinite x) (isFinite y)

/-- Upward-rounded subtraction of represented inputs is an upper bound on their exact difference. -/
theorem le_toEReal_sub_up {fmt : FloatFormat} {r s : ℝ}
    (x : At fmt r) (y : At fmt s) (hfmt : fmt.isIEEE = true) :
    ((r - s : ℝ) : EReal) ≤ Model.toEReal (Model.sub x.val y.val (mode := .up)) := by
  simpa using
    Model.le_toEReal_sub_up x.val y.val hfmt (isFinite x) (isFinite y)

/--
Downward-rounded multiplication of represented inputs is a lower bound on their exact product.
-/
theorem toEReal_mul_down_le {fmt : FloatFormat} {r s : ℝ}
    (x : At fmt r) (y : At fmt s) (hfmt : fmt.isIEEE = true) :
    Model.toEReal (Model.mul x.val y.val (mode := .down)) ≤ ((r * s : ℝ) : EReal) := by
  simpa using
    Model.toEReal_mul_down_le x.val y.val hfmt (isFinite x) (isFinite y)

/-- Upward-rounded multiplication of represented inputs is an upper bound on their exact product. -/
theorem le_toEReal_mul_up {fmt : FloatFormat} {r s : ℝ}
    (x : At fmt r) (y : At fmt s) (hfmt : fmt.isIEEE = true) :
    ((r * s : ℝ) : EReal) ≤ Model.toEReal (Model.mul x.val y.val (mode := .up)) := by
  simpa using
    Model.le_toEReal_mul_up x.val y.val hfmt (isFinite x) (isFinite y)

/-- Downward-rounded division bounds the exact quotient when the represented divisor is nonzero. -/
theorem toEReal_div_down_le {fmt : FloatFormat} {r s : ℝ}
    (x : At fmt r) (y : At fmt s) (hfmt : fmt.isIEEE = true)
    (hy0 : Model.isZero y.val = false) :
    Model.toEReal (Model.div x.val y.val (mode := .down)) ≤ ((r / s : ℝ) : EReal) := by
  simpa using
    Model.toEReal_div_down_le x.val y.val hfmt (isFinite x) (isFinite y) hy0

/-- Upward-rounded division bounds the exact quotient when the represented divisor is nonzero. -/
theorem le_toEReal_div_up {fmt : FloatFormat} {r s : ℝ}
    (x : At fmt r) (y : At fmt s) (hfmt : fmt.isIEEE = true)
    (hy0 : Model.isZero y.val = false) :
    ((r / s : ℝ) : EReal) ≤ Model.toEReal (Model.div x.val y.val (mode := .up)) := by
  simpa using
    Model.le_toEReal_div_up x.val y.val hfmt (isFinite x) (isFinite y) hy0

/-- Downward-rounded square root bounds the exact square root of a nonnegative represented value. -/
theorem toEReal_sqrt_down_le {fmt : FloatFormat} {r : ℝ}
    (x : At fmt r) (hfmt : fmt.isIEEE = true) (hr : 0 ≤ r) :
    Model.toEReal (Model.sqrt x.val (mode := .down)) ≤ ((Real.sqrt r : ℝ) : EReal) := by
  simpa using
    Model.toEReal_sqrt_down_le_of_nonnegative x.val hfmt (isFinite x)
      (show 0 ≤ Model.toReal x.val by simpa using hr)

/-- Upward-rounded square root bounds the exact square root of a nonnegative represented value. -/
theorem le_toEReal_sqrt_up {fmt : FloatFormat} {r : ℝ}
    (x : At fmt r) (hfmt : fmt.isIEEE = true) (hr : 0 ≤ r) :
    ((Real.sqrt r : ℝ) : EReal) ≤ Model.toEReal (Model.sqrt x.val (mode := .up)) := by
  simpa using
    Model.le_toEReal_sqrt_up_of_nonnegative x.val hfmt (isFinite x)
      (show 0 ≤ Model.toReal x.val by simpa using hr)

/-- Negation transports the real index without rounding. -/
@[inline] def neg {fmt : FloatFormat} {r : ℝ} (x : At fmt r) : At fmt (-r) :=
  ⟨Model.neg x.val, Operation.Finite1.denote (neg_refines fmt) x.property⟩

/-- Addition transports real indices through one nearest-even rounding step. -/
@[inline] def add {fmt : FloatFormat} {r s : ℝ} (x : At fmt r) (y : At fmt s)
    (hfmt : fmt.isIEEE = true)
    (hfinite : Model.isFinite (Model.add x.val y.val) = true) :
    At fmt (roundAt fmt (r + s)) :=
  ⟨Model.add x.val y.val,
    Operation.Finite2If.denote (add_refines fmt hfmt) x.property y.property hfinite⟩

/-- Subtraction transports real indices through one nearest-even rounding step. -/
@[inline] def sub {fmt : FloatFormat} {r s : ℝ} (x : At fmt r) (y : At fmt s)
    (hfmt : fmt.isIEEE = true)
    (hfinite : Model.isFinite (Model.sub x.val y.val) = true) :
    At fmt (roundAt fmt (r - s)) :=
  ⟨Model.sub x.val y.val,
    Operation.Finite2If.denote (sub_refines fmt hfmt) x.property y.property hfinite⟩

/-- Multiplication transports real indices through one nearest-even rounding step. -/
@[inline] def mul {fmt : FloatFormat} {r s : ℝ} (x : At fmt r) (y : At fmt s)
    (hfmt : fmt.isIEEE = true)
    (hfinite : Model.isFinite (Model.mul x.val y.val) = true) :
    At fmt (roundAt fmt (r * s)) :=
  ⟨Model.mul x.val y.val,
    Operation.Finite2If.denote (mul_refines fmt hfmt) x.property y.property hfinite⟩

/-- Fused multiply-add transports real indices through one nearest-even rounding step. -/
@[inline] def fma {fmt : FloatFormat} {r s t : ℝ}
    (x : At fmt r) (y : At fmt s) (z : At fmt t)
    (hfmt : fmt.isIEEE = true)
    (hfinite : Model.isFinite (Model.fma x.val y.val z.val) = true) :
    At fmt (roundAt fmt (r * s + t)) :=
  ⟨Model.fma x.val y.val z.val,
    Operation.Finite3If.denote (fma_refines fmt hfmt) x.property y.property z.property hfinite⟩

/--
A cast from any finite source descriptor into an IEEE destination transports its real index
through one destination rounding.
-/
@[inline] def cast {src dst : FloatFormat} {r : ℝ} (x : At src r)
    (hdst : dst.isIEEE = true)
    (hfinite : Model.isFinite (Model.cast src dst x.val) = true) :
    At dst (roundAt dst r) :=
  ⟨Model.cast src dst x.val,
    Operation.Finite1If.denote (cast_refines src dst hdst) x.property hfinite⟩

/-- Lifting a finite model value records that value as the carrier. -/
@[simp] theorem value_ofFinite {fmt : FloatFormat} (x : Model fmt)
    (hfinite : Model.isFinite x = true) :
    (ofFinite x hfinite).val = x :=
  rfl

/-- The carrier of a negated witness is the model negation. -/
@[simp] theorem value_neg {fmt : FloatFormat} {r : ℝ} (x : At fmt r) :
    (neg x).val = Model.neg x.val :=
  rfl

/-- The carrier of a finite sum witness is the model sum. -/
@[simp] theorem value_add {fmt : FloatFormat} {r s : ℝ} (x : At fmt r) (y : At fmt s)
    (hfmt : fmt.isIEEE = true)
    (hfinite : Model.isFinite (Model.add x.val y.val) = true) :
    (add x y hfmt hfinite).val = Model.add x.val y.val :=
  rfl

/-- The carrier of a finite difference witness is the model difference. -/
@[simp] theorem value_sub {fmt : FloatFormat} {r s : ℝ} (x : At fmt r) (y : At fmt s)
    (hfmt : fmt.isIEEE = true)
    (hfinite : Model.isFinite (Model.sub x.val y.val) = true) :
    (sub x y hfmt hfinite).val = Model.sub x.val y.val :=
  rfl

/-- The carrier of a finite product witness is the model product. -/
@[simp] theorem value_mul {fmt : FloatFormat} {r s : ℝ} (x : At fmt r) (y : At fmt s)
    (hfmt : fmt.isIEEE = true)
    (hfinite : Model.isFinite (Model.mul x.val y.val) = true) :
    (mul x y hfmt hfinite).val = Model.mul x.val y.val :=
  rfl

/-- The carrier of a finite fused multiply-add witness is the model fused multiply-add. -/
@[simp] theorem value_fma {fmt : FloatFormat} {r s t : ℝ}
    (x : At fmt r) (y : At fmt s) (z : At fmt t)
    (hfmt : fmt.isIEEE = true)
    (hfinite : Model.isFinite (Model.fma x.val y.val z.val) = true) :
    (fma x y z hfmt hfinite).val = Model.fma x.val y.val z.val :=
  rfl

/-- The carrier of a finite cast witness is the model cast. -/
@[simp] theorem value_cast {src dst : FloatFormat} {r : ℝ} (x : At src r)
    (hdst : dst.isIEEE = true)
    (hfinite : Model.isFinite (Model.cast src dst x.val) = true) :
    (cast x hdst hfinite).val = Model.cast src dst x.val :=
  rfl

end At
end Model
end FloatLib.Floats.Formats.BinaryInterchange
