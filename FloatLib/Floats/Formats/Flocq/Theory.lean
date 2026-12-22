/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.Flocq.Theory.Analysis.Absorption
public import FloatLib.Floats.Formats.Flocq.Theory.Analysis.Neighbors
public import FloatLib.Floats.Formats.Flocq.Theory.Analysis.StandardUlp
public import FloatLib.Floats.Formats.Flocq.Theory.Analysis.Sterbenz
public import FloatLib.Floats.Formats.Flocq.Theory.Analysis.SterbenzFLT
public import FloatLib.Floats.Formats.Flocq.Theory.Analysis.Ulp
public import FloatLib.Floats.Formats.Flocq.Theory.Arithmetic
public import FloatLib.Floats.Formats.Flocq.Theory.Automation
public import FloatLib.Floats.Formats.Flocq.Theory.Core
public import FloatLib.Floats.Formats.Flocq.Theory.Error.Addition
public import FloatLib.Floats.Formats.Flocq.Theory.Error.Bounds
public import FloatLib.Floats.Formats.Flocq.Theory.Error.Directed
public import FloatLib.Floats.Formats.Flocq.Theory.Error.DivisionSqrt
public import FloatLib.Floats.Formats.Flocq.Theory.Error.Exactness
public import FloatLib.Floats.Formats.Flocq.Theory.Error.Multiplication
public import FloatLib.Floats.Formats.Flocq.Theory.Error.Relative
public import FloatLib.Floats.Formats.Flocq.Theory.Format.Digits
public import FloatLib.Floats.Formats.Flocq.Theory.Format.Formats
public import FloatLib.Floats.Formats.Flocq.Theory.Format.Generic
public import FloatLib.Floats.Formats.Flocq.Theory.Format.Magnitude
public import FloatLib.Floats.Formats.Flocq.Theory.Format.Theorems
public import FloatLib.Floats.Formats.Flocq.Theory.NumericalSystem
public import FloatLib.Floats.Formats.Flocq.Theory.Rounding.Affine
public import FloatLib.Floats.Formats.Flocq.Theory.Rounding.Away
public import FloatLib.Floats.Formats.Flocq.Theory.Rounding.Core
public import FloatLib.Floats.Formats.Flocq.Theory.Rounding.Double
public import FloatLib.Floats.Formats.Flocq.Theory.Rounding.Generic
public import FloatLib.Floats.Formats.Flocq.Theory.Rounding.Modes
public import FloatLib.Floats.Formats.Flocq.Theory.Rounding.Nearest
public import FloatLib.Floats.Formats.Flocq.Theory.Rounding.Odd
public import FloatLib.Floats.Formats.Flocq.Theory.Rounding.Order
public import FloatLib.Floats.Formats.Flocq.Theory.Rounding.Predicates
public import FloatLib.Floats.Formats.Flocq.Theory.Rounding.Properties
public import FloatLib.Floats.Formats.Flocq.Theory.Scalar.NF
public import FloatLib.Floats.Formats.Flocq.Theory.Scalar.Representable
public import FloatLib.Floats.Formats.Flocq.Theory.Special.FTZ

/-!
# Flocq-style rounded-real theory

Import this module for the whole rounded-real theory: the radix-parametric format and rounding
theory, exact mantissa and exponent negation and multiplication, and the rounded scalar `NF`. None
of it depends on concrete IEEE bit encodings. The definitions you'll meet most are `FloatRep`,
`GenericRepresentable`, `round`, `ulp`, and `bpow`. For a smaller dependency set, import a child
module.

## Analysis

The `Analysis` modules provide ULP functions, adjacent representable values, and Sterbenz's
exact-subtraction results. `Theory.Error.Addition` proves that the error of an addition rounded to
nearest is representable, which is the specification of the TwoSum and FastTwoSum error-free
transformations. The step-by-step exactness of those algorithms themselves is not formalized.

## Error

The `Error` modules collect generic error results. Format-specific `BinaryInterchange.Model.roundAt`
theorems use them, and so do runtime-refinement proofs, verifier margins, and numerical analyses.

## Format

The `Format` modules develop magnitude, exponent selection, and representability, organized the
way Flocq organizes its generic formats. If all you need is a format predicate, import its defining
module and skip the rounding and error theory.

## Rounding

The `Rounding` modules hold rounding functions and their semantic laws: directed modes, nearest
choices, order properties, round-to-odd, round-away, and double rounding. The split is simple. A
format supplies the grid of representable values, and a rounding policy picks a point on it.
`Rounding.Modes` names six of these rules, the five IEEE 754 rounding-direction attributes and
rounding away from zero.

## Scalar

`NF` is the scalar face of generic rounding, and this folder keeps the carrier and its
representability invariant together. A raw `NF` may hold any real value, so a statement that needs
the value on the declared grid assumes `NF.IsRepresentable`.

## References

- S. Boldo and G. Melquiond, "Flocq: A Unified Library for Proving Floating-Point Algorithms in
  Coq," *IEEE ARITH*, 2011, doi:10.1109/ARITH.2011.40.
- IEEE, *IEEE Standard for Floating-Point Arithmetic*, IEEE 754-2019, Sections 4 and 7.
- P. H. Sterbenz, *Floating-Point Computation*, Prentice-Hall, 1974.
- N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, second edition, SIAM, 2002.
- D. Goldberg, "What Every Computer Scientist Should Know About Floating-Point Arithmetic,"
  *ACM Computing Surveys* 23(1), 1991, doi:10.1145/103162.103163.
-/

@[expose] public section
