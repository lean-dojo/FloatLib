/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module -- shake: keep-all

public meta import FloatLib.Tactic.FloatInfo.IEEE754.Native
public import FloatLib.Floats.Formats.IEEE754.Environment
public import FloatLib.Floats.Formats.IEEE754.Native
public import FloatLib.Floats.Formats.IEEE754.Native.AddSub
public import FloatLib.Floats.Formats.IEEE754.Native.Compare
public import FloatLib.Floats.Formats.IEEE754.Native.Half
public import FloatLib.Floats.Formats.IEEE754.Native.Integer
public import FloatLib.Floats.Formats.IEEE754.Native.Literal
public import FloatLib.Floats.Formats.IEEE754.Native.MulDiv
public import FloatLib.Floats.Formats.IEEE754.Native.Operations
public import FloatLib.Floats.Formats.IEEE754.Native.Representation
public import FloatLib.Floats.Formats.IEEE754.Native.Sqrt

/-!
# IEEE 754 format packages

FloatLib computes binary32 and binary64 with its own proved software kernels, and Lean has
`Float32` and `Float` built in. This package is where the two meet. `IEEE754.Native` is the
boundary from the parameterized `ExecFloat.Binary` family to Lean's runtime `Float32` and binary64
`Float`, and every crossing is a call you make, with a model behind it. IEEE layouts, semantics,
and certified execution stay in `Formats.BinaryInterchange`. This package also exports the
separate native 16-bit carriers `Floats.Native.Half` and `Floats.Native.BFloat16`, which share one
parameterized representation. Their normalization is proved; their host arithmetic is unchecked.

This entry point exports the packed-model representation, comparisons, integer conversions,
scientific literals, and arithmetic agreements for `Float32` and `Float`. `Native.Operations`
relates addition, multiplication, division, square root, fused multiply-add, absolute value and
extrema on every native input to the corresponding operations on the operands imported by
`ofFloat32` into binary32 or by `ofFloat` into binary64. Rounded arithmetic here is nearest-even.
Negation and subtraction agree after canonicalizing the result word: negating a NaN can change its
sign bit. On model words, `Model.sub_eq_ofModel_sub_of_not_isNaN_right` gives bit-for-bit
agreement when the left word is canonical and the right word is not a NaN. These theorems
concern Lean's logical operations, not the host instructions. Importing this module also
registers `#float_info` reports for both native types.

`IEEE754.Environment` holds the operations of IEEE 754-2019 that concern the programming
environment and no datum: the conformance predicates `is754version1985`, `is754version2008` and
`is754version2019` (§5.7.1), and the dynamic rounding modes of §9.3 as a value, `Modes`.

## Reference

* IEEE Standard for Floating-Point Arithmetic, IEEE 754-2019,
  <https://doi.org/10.1109/IEEESTD.2019.8766229>.
-/

@[expose] public section
