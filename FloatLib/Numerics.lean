/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Executable.Comparison
public import FloatLib.Numerics.Executable.Conversion.Proof
public import FloatLib.Numerics.Executable.ModelCodec
public import FloatLib.Numerics.Executable.Packed
public import FloatLib.Numerics.ApproxError
public import FloatLib.Numerics.Capabilities
public import FloatLib.Numerics.Coeff.Defect
public import FloatLib.Numerics.Core
public import FloatLib.Numerics.Enclosure
public import FloatLib.Numerics.Exact
public import FloatLib.Numerics.IEEEComparison
public import FloatLib.Numerics.IEEEStatus.Proof
public import FloatLib.Numerics.Kernel.BallProof
public import FloatLib.Numerics.Kernel.FracProof
public import FloatLib.Numerics.Kernel.ModProof
public import FloatLib.Numerics.Kernel.MultiplicativeProof
public import FloatLib.Numerics.Kernel.RootProof
public import FloatLib.Numerics.Kernel.SeqProof
public import FloatLib.Numerics.MixedError.Basic
public import FloatLib.Numerics.MixedError.Elementary
public import FloatLib.Numerics.Operation
public import FloatLib.Numerics.Packed.DotProof
public import FloatLib.Numerics.Packed.F2Proof
public import FloatLib.Numerics.Packed.MatrixProof
public import FloatLib.Numerics.Packed.OrderProof
public import FloatLib.Numerics.Quantization
public import FloatLib.Numerics.Quantization.Affine.Real
public import FloatLib.Numerics.Quantization.Automation
public import FloatLib.Numerics.Quantization.Spec
public import FloatLib.Numerics.Reduction
public import FloatLib.Numerics.Reduction.Blocked
public import FloatLib.Numerics.Reduction.Error
public import FloatLib.Numerics.Refine.Certificate
public import FloatLib.Numerics.Refine.Search
public import FloatLib.Numerics.Refine.Table
public import FloatLib.Numerics.Representations
public import FloatLib.Numerics.ShiftRightJam.Proof
public import FloatLib.Tactic.Cover -- shake: keep (public reexport)
public import FloatLib.Tactic.FloatFormat -- shake: keep (public reexport)
public import FloatLib.Tactic.Interval
public import FloatLib.Tactic.Interval.Constraints -- shake: keep (public reexport)
public import FloatLib.Tactic.LaneTable -- shake: keep (public reexport)
public import FloatLib.Tactic.Numerics
public import FloatLib.Tactic.Refines -- shake: keep (public reexport)
public import FloatLib.Util.Packed

/-!
# Representation-independent numerical semantics

This layer holds the mathematics that FloatLib's formats share, stated without committing to an
encoding: numerical systems, exact dyadic and rational values, quantization contracts, reduction
errors, mixed relative and absolute error bounds, and the primitive representations that the
concrete formats use.

`At` and `AtFinite` attach erased proofs to a system's runtime carrier. Optional capabilities state
the order, radix, rounding, error, or block-scaling assumptions that a theorem needs.

`Packed` keeps a row of integers in one natural number, one integer per lane, so that the kernel
checks a numerical certificate with a few big-number operations: range checks, sums, products by
Kronecker substitution, dot products, windows, rounding to a coarser grid and sum-of-squares
checks. Its
soundness theorems say what each check means for the integer lists, and `packed_row` brings large
rows in as raw literals. `Coeff` reads such rows as Laurent and trigonometric polynomials and turns
the checks into bounds on the unit circle and on intervals. Its Wiener algebra of absolutely
summable Fourier series turns kernel-checked defects into exact inverses and inverse square roots.
`interval` proves bounds on a trigonometric polynomial over the whole circle, a polynomial or a
Chebyshev series over an interval, and the norm of a polynomial on the unit circle of `ℂ` from
their coefficients, before it tries any box.

`Refine` is refinement between specifications: a spec is the results it allows on each input, and
`Refine.Refines under level impl spec` says that every result of `impl` matches one `spec` allows,
under the premises `under` and at the level `level` (the same bits, the same value once read, or
within `ε`). Its laws compose refinements one after another, side by side and over families, and
`Refine.Certificate` turns a checked witness into a refinement. `Refine.Contract` and
`Refine.Profile` are its instances for arithmetic: what an operation may return, in any format
given as a `Refine.Arithmetic`, and `Refine.Table` gives one to a format from the rational values
of its words, rounding by value. Libraries built on FloatLib state their refinements with the same
notion.

Use these definitions when you implement a format or prove a result that doesn't depend on its
encoding. Application examples start with `import FloatLib`, and the concrete families are under
`FloatLib.Floats.Formats`.
-/

@[expose] public section
