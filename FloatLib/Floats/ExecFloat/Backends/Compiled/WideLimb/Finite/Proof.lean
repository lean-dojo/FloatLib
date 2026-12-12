/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.ExecFloat.Backends.Compiled.Generic.Kernel.Proof
public import FloatLib.Floats.Formats.BinaryInterchange.Spec.Dyadic

/-!
# From the compact finite kernels to the reference operations

An accepted wide-limb operation returns the same word as the compact finite kernel. The
`FiniteKernel` theorems identify that word with `Spec.add`, `Spec.mul` or `Spec.fma`; this module
retains the corresponding wide-limb names. The decoding and sum-commutativity lemmas used for
alignment come from `FiniteKernel` and `FiniteScaleAdd`, respectively.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model.WideLimb

variable {fmt : FloatFormat}

/-- An accepted compact finite addition is the reference addition. -/
theorem spec_add_of_add?_eq_some (x y r : Model fmt) (h : FiniteKernel.add? x y = some r) :
    Spec.add x y = r :=
  (FiniteKernel.eq_spec_of_add?_eq_some h).symm

/-- An accepted compact finite multiplication is the reference multiplication. -/
theorem spec_mul_of_mul?_eq_some (x y r : Model fmt) (h : FiniteKernel.mul? x y = some r) :
    Spec.mul x y = r :=
  (FiniteKernel.eq_spec_of_mul?_eq_some h).symm

/-- An accepted compact finite fused multiply-add is the reference fused multiply-add. -/
theorem spec_fma_of_fma?_eq_some (x y z r : Model fmt) (h : FiniteKernel.fma? x y z = some r) :
    Spec.fma x y z = r :=
  (FiniteKernel.eq_spec_of_fma?_eq_some h).symm

/-- Negating a conventional IEEE value flips only the decoded sign. -/
theorem decode?_neg (hieee : fmt.isIEEE = true) (m : Model fmt) :
    FiniteKernel.decode? (neg m) =
      (FiniteKernel.decode? m).map fun c => { c with sign := !c.sign } :=
  FiniteKernel.decode?_neg hieee m

/-- The unsigned-scale exact sum does not depend on the order of its operands. -/
theorem roundSum_comm (roundOffset : Nat) (aSign bSign : Bool)
    (a sa b sb : Nat) :
    FiniteScaleAdd.roundSum fmt roundOffset aSign bSign a sa b sb =
      FiniteScaleAdd.roundSum fmt roundOffset bSign aSign b sb a sa :=
  FiniteScaleAdd.roundSum_comm roundOffset aSign bSign a sa b sb

end FloatLib.Floats.Formats.BinaryInterchange.Model.WideLimb
