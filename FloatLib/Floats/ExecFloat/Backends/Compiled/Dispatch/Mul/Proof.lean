/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.ExecFloat.Backends.Compiled.Dispatch.Mul.Runtime
public import FloatLib.Floats.ExecFloat.Backends.Compiled.FixedLimb.Pair.Multiplication.Proof
public import FloatLib.Floats.ExecFloat.Backends.Compiled.Generic.Kernel.Proof
public import FloatLib.Floats.ExecFloat.Backends.Compiled.Word.Full.Core.Proof -- shake: keep (public reexport)
public import FloatLib.Floats.ExecFloat.Backends.Compiled.Word.Narrow.Agreement
public import FloatLib.Floats.ExecFloat.Backends.Compiled.Word.Small.Mul.Proof
public import FloatLib.Floats.ExecFloat.Backends.Compiled.Word.TwoWordMul.Proof
public import FloatLib.Floats.Formats.BinaryInterchange.Spec.Dyadic
/-!
# Correctness of multiplication backends

The binary32, fixed-pair, one-word and two-word kernels all refine `Spec.mul` when they accept.
Binary64 uses the two-word kernel. A decline, or a descriptor outside all four routes, reaches
`generic`, which agrees with `Spec.mul` on every input. `Mul.Runtime` loads without these proofs.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model
namespace MulBackend

open FiniteKernel (fallback_eq_of_refines eq_spec_of_mul?_eq_some)

/-- Compact generic multiplication equals the exact-dyadic `Spec.mul` on every input. -/
theorem generic_eq_spec {fmt : FloatFormat} (x y : Model fmt) :
    generic x y = Spec.mul x y := by
  unfold generic Spec.mul
  rw [FiniteKernel.mulRuntime_eq, FiniteKernel.mul_eq_spec]
  cases hx : toDyadic? x with
  | none =>
      cases toDyadic? y <;>
        simp only [] <;>
        rfl
  | some dx =>
    cases hy : toDyadic? y with
      | none =>
          simp only []
          rfl
      | some dy =>
          by_cases hzero : dx.significand = 0 ∨ dy.significand = 0 <;>
            simp [hzero]

/--
Multiplication through the native fixed-format and parameterized one- and two-word kernels
equals `Spec.mul` for every descriptor and on every input, exceptional values included.
-/
theorem word_eq_spec {fmt : FloatFormat} (x y : Model fmt) :
    word x y = Spec.mul x y := by
  unfold word
  split
  · rename_i h32
    have hfmt := FloatFormat.eq_binary32_of_isBinary32 h32
    subst fmt
    cases hx : toDyadic? x with
    | none =>
        cases hy : toDyadic? y <;>
          simp [Spec.mul, NativeBinary32.mulFiniteWord_eq, NativeBinary32.mulFinite_eq,
            generic_eq_spec, hx, hy]
    | some dx =>
        cases hy : toDyadic? y with
        | none =>
            simp [Spec.mul, NativeBinary32.mulFiniteWord_eq, NativeBinary32.mulFinite_eq,
              generic_eq_spec, hx, hy]
        | some dy =>
            by_cases hzero : dx.significand = 0 ∨ dy.significand = 0 <;>
              simp [Spec.mul, NativeBinary32.mulFiniteWord_eq, NativeBinary32.mulFinite_eq,
                hx, hy, hzero]
  split
  · exact fallback_eq_of_refines eq_spec_of_mul?_eq_some
      (NativePair.mulNormalLimb_refines ‹_› x y) (generic_eq_spec x y)
  split
  · rename_i heligible
    dsimp only
    split
    · exact generic_eq_spec x y
    · rename_i hdecline
      refine eq_spec_of_mul?_eq_some (NativeSmallWordMul.mulNormal_refines heligible x y _ ?_)
      rw [← NativeSmallWordMul.mulNormalWord_decode heligible]
      simp [hdecline]
  split
  · exact fallback_eq_of_refines eq_spec_of_mul?_eq_some
      (NativeTwoWordMul.mulNormal_refines ‹_› x y) (generic_eq_spec x y)
  · exact generic_eq_spec x y

end MulBackend

end Model

end FloatLib.Floats.Formats.BinaryInterchange
