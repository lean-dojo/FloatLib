/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Recommended.Runtime

/-!
# `exp`, `expm1`, `log` and `logp1` in every rounding direction, with flags

`Transcendentals.CorrectlyRounded` has `exp`, `expm1`, `log` and `logp1` to nearest-even, as
values. This module gives the same four functions of IEEE 754-2019 §9.2 as the other
recommended functions are given in `Transcendentals.Recommended`: each returns an
`IEEEOutcome`, the value with its exception flags and ternary value, and takes the rounding
direction `mode` (nearest-even by default). The special cases are those of ISO/IEC 9899:2024
(C23, N3220); each operation cites its clause below.

`Transcendentals.Recommended.Runtime` defines the shared tables over `ComparisonRounding.Operand`:
`expRule`, `expm1Rule` and `logRule` say what each function delivers at a finite operand and at
an infinity, and locate a real result by the exact comparators
`ElementaryComparison.prepareExp` and `prepareLog`. The decimal formats apply the same tables.
The four operations here specialize `UnaryFunction.apply`. It uses `ComparisonRounding.unary`
and tries an enclosure first for nearest-even (`expHint`, `logHint`). The exact comparison
has no fixed refinement budget. In `Directed.Proof`, `exp_roundsTo`, `expm1_roundsTo`,
`log_roundsTo` and `logp1_roundsTo` prove `RoundsTo` in every direction for a finite operand
in the function's domain whose real result is nonzero.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.BinaryInterchange.Model.Transcendentals.Directed

open CorrectlyRounded (UnaryFunction)

/--
IEEE 754-2019 §9.2 `exp` (ISO/IEC 9899:2024 7.12.6.1, F.10.3.1): `e ^ x` with one rounding in
`mode` (nearest-even by default), the value with its flags. `exp (±0)` is 1, `exp (-∞)` is `+0`
and `exp (+∞)` is `+∞`.
-/
def exp {fmt : FloatFormat} (x : Model fmt) (mode : IEEERoundingMode := .nearest) :
    IEEEOutcome fmt :=
  UnaryFunction.exp.apply x mode

/--
IEEE 754-2019 §9.2 `expm1` (ISO/IEC 9899:2024 7.12.6.6, F.10.3.6): `e ^ x - 1` with one
rounding in `mode`, the value with its flags. `expm1 (±0)` is `±0`, `expm1 (-∞)` is -1 and
`expm1 (+∞)` is `+∞`.
-/
def expm1 {fmt : FloatFormat} (x : Model fmt) (mode : IEEERoundingMode := .nearest) :
    IEEEOutcome fmt :=
  UnaryFunction.expm1.apply x mode

/--
IEEE 754-2019 §9.2 `log` (ISO/IEC 9899:2024 7.12.6.11, F.10.3.11): the natural logarithm with
one rounding in `mode`, the value with its flags. `log (±0)` is `-∞` with `divideByZero`,
`log 1` is `+0`, a negative operand is invalid and `log (+∞)` is `+∞`.
-/
def log {fmt : FloatFormat} (x : Model fmt) (mode : IEEERoundingMode := .nearest) :
    IEEEOutcome fmt :=
  UnaryFunction.log.apply x mode

/--
IEEE 754-2019 §9.2 `logp1` (ISO/IEC 9899:2024 `log1p`, 7.12.6.14, F.10.3.14): the natural
logarithm of the exact `1 + x` with one rounding in `mode`, the value with its flags.
`logp1 (±0)` is `±0`, `logp1 (-1)` is `-∞` with `divideByZero`, an operand below -1 is invalid
and `logp1 (+∞)` is `+∞`.
-/
def logp1 {fmt : FloatFormat} (x : Model fmt) (mode : IEEERoundingMode := .nearest) :
    IEEEOutcome fmt :=
  UnaryFunction.logp1.apply x mode

end FloatLib.Floats.Formats.BinaryInterchange.Model.Transcendentals.Directed
