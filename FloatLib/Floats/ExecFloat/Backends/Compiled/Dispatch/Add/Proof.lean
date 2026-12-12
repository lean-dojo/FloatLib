/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.ExecFloat.Backends.Compiled.FixedLimb.Pair.Addition.Proof
public import FloatLib.Floats.ExecFloat.Backends.Compiled.Word.Full.Addition.Proof
public import FloatLib.Floats.ExecFloat.Backends.Compiled.Word.Narrow.Agreement
public import FloatLib.Floats.ExecFloat.Backends.Compiled.Word.Small.Finite.Proof
public import FloatLib.Floats.Formats.BinaryInterchange.Spec.Dyadic

/-!
# Correctness of addition and subtraction backends

Addition can take several paths: generic exact arithmetic, the one-word `UInt64` kernel of
`NativeSmallWordAdd`, native small-word decoding into the compiled component kernel, binary32,
binary64, and fixed limbs. All of them refine the same format-generic `Spec.add` and `Spec.sub`.
Accepted specialized results agree with the finite kernel and declined paths use `generic`, and
together these refinements give `word_eq_spec` and `subWord_eq_spec` for every descriptor and
operand pair, exceptional values included.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange
namespace Model

namespace AddBackend

open FiniteKernel (fallback_eq_of_refines eq_spec_of_add?_eq_some)

/-- Compact generic addition equals the exact-dyadic `Spec.add` on every input. -/
theorem generic_eq_spec {fmt : FloatFormat} (x y : Model fmt) :
    generic x y = Spec.add x y := by
  unfold generic Spec.add
  rw [FiniteKernel.addRuntime_eq, FiniteKernel.add_eq_spec]
  cases toDyadic? x <;>
    cases toDyadic? y <;>
    simp only [beq_iff_eq] <;>
    rfl

/-- The binary64 fallback equals `Spec.add` on all inputs. For subtraction its right operand is
`neg y`, as in the definition of `Spec.sub`. -/
theorem binary64Tail_eq_spec {fmt : FloatFormat} (h64 : FloatFormat.IsBinary64 fmt)
    (subtract : Bool) (x y : Model fmt) :
    binary64Tail h64 subtract x y = Spec.add x (if subtract then neg y else y) := by
  obtain rfl := FloatFormat.eq_binary64_of_isBinary64 h64
  cases subtract <;> unfold binary64Tail <;> dsimp only <;> split
  · apply eq_spec_of_add?_eq_some
    simpa [NativeBinary64.addFinite_eq_addFiniteComponents, NativeBinary64.addFiniteComponents_eq]
      using ‹NativeBinary64.addFinite? x y = _›
  · exact generic_eq_spec x y
  · apply eq_spec_of_add?_eq_some
    simpa [NativeBinary64.subFinite_eq_addFiniteComponents_negate,
      NativeBinary64.addFiniteComponents_eq] using ‹NativeBinary64.subFinite? x y = _›
  · exact generic_eq_spec x (neg y)

/--
Native fixed-format and reusable one-word dispatch equals `Spec.add` for every descriptor and on
every input, exceptional values included.
-/
theorem word_eq_spec {fmt : FloatFormat} (x y : Model fmt) :
    word x y = Spec.add x y := by
  unfold word
  split
  · rename_i h32
    have hfmt := FloatFormat.eq_binary32_of_isBinary32 h32
    subst fmt
    simp only [eq_mp_eq_cast, cast_eq, NativeBinary32.addFiniteWord_eq,
      NativeBinary32.addFinite_eq, eq_mpr_eq_cast, generic_eq_spec, Spec.add, beq_iff_eq,
      FloatFormat.isIEEE_binary32, invalidResult_eq_canonicalNaN_of_isIEEE]
    cases hx : toDyadic? x <;>
      cases hy : toDyadic? y <;>
      simp_all
  split
  · rename_i h64
    have hfmt := FloatFormat.eq_binary64_of_isBinary64 h64
    subst fmt
    refine fallback_eq_of_refines eq_spec_of_add?_eq_some (fun sum hsum => by
      simpa using NativeSmallWordAdd.addFinite_refines (by decide) x y sum false hsum) ?_
    exact binary64Tail_eq_spec h64 false x y
  split
  · exact fallback_eq_of_refines eq_spec_of_add?_eq_some
      (fun sum hsum => by rwa [NativePair.addFinite_eq ‹_›] at hsum)
      (generic_eq_spec x y)
  split
  · exact fallback_eq_of_refines eq_spec_of_add?_eq_some (fun sum hsum => by
      simpa using NativeSmallWordAdd.addFinite_refines ‹_› x y sum false hsum)
      (generic_eq_spec x y)
  split
  · exact fallback_eq_of_refines eq_spec_of_add?_eq_some
      (fun sum hsum => by rwa [NativeSmallWordFinite.addFinite_eq ‹_›] at hsum)
      (generic_eq_spec x y)
  · exact generic_eq_spec x y

/--
Native fixed-format and reusable one-word dispatch equals `Spec.sub` for every descriptor and on
every input, exceptional values included.
-/
theorem subWord_eq_spec {fmt : FloatFormat} (x y : Model fmt) :
    subWord x y = Spec.sub x y := by
  unfold subWord Spec.sub
  split
  · rename_i h32
    have hfmt := FloatFormat.eq_binary32_of_isBinary32 h32
    subst fmt
    simp only [eq_mp_eq_cast, cast_eq, NativeBinary32.negate_eq, NativeBinary32.addFiniteWord_eq,
      NativeBinary32.addFinite_eq, eq_mpr_eq_cast, generic_eq_spec, Spec.add, signBit_neg,
      FloatFormat.isIEEE_binary32, FloatFormat.supportsSignedZero_eq_true_of_isIEEE, ↓reduceIte,
      beq_iff_eq, invalidResult_eq_canonicalNaN_of_isIEEE]
    cases hx : toDyadic? x <;>
      cases hy : toDyadic? (neg y) <;>
      simp_all
  split
  · rename_i h64
    have hfmt := FloatFormat.eq_binary64_of_isBinary64 h64
    subst fmt
    refine fallback_eq_of_refines eq_spec_of_add?_eq_some (fun difference hdifference => by
      simpa using
        NativeSmallWordAdd.addFinite_refines (by decide) x y difference true hdifference) ?_
    exact binary64Tail_eq_spec h64 true x y
  split
  · exact fallback_eq_of_refines eq_spec_of_add?_eq_some
      (fun difference hdifference => by rwa [NativePair.subFinite_eq ‹_›] at hdifference)
      (generic_eq_spec x (neg y))
  split
  · exact fallback_eq_of_refines eq_spec_of_add?_eq_some (fun difference hdifference => by
      simpa using NativeSmallWordAdd.addFinite_refines ‹_› x y difference true hdifference)
      (generic_eq_spec x (neg y))
  split
  · exact fallback_eq_of_refines eq_spec_of_add?_eq_some (fun difference hdifference => by
      rwa [NativeSmallWordFinite.addFinite_eq ‹_›] at hdifference)
      (generic_eq_spec x (neg y))
  · exact generic_eq_spec x (neg y)

end AddBackend
end Model
end FloatLib.Floats.Formats.BinaryInterchange
