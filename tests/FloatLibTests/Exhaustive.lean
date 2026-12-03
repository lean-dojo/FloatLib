/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

import FloatLibTests.Exhaustive.BesselIThrough
import FloatLibTests.Exhaustive.BesselIeThrough
import FloatLibTests.Exhaustive.BesselJThrough
import FloatLibTests.Exhaustive.ErfInvThrough
import FloatLibTests.Exhaustive.ErfThrough
import FloatLibTests.Exhaustive.ErfcxThrough
import FloatLibTests.Exhaustive.GammaThrough
import FloatLibTests.Exhaustive.IncompleteBetaThrough
import FloatLibTests.Exhaustive.IncompleteGammaGradThrough
import FloatLibTests.Exhaustive.IncompleteGammaThrough
import FloatLibTests.Exhaustive.LogAddExpThrough
import FloatLibTests.Exhaustive.NdtrThrough
import FloatLibTests.Exhaustive.NdtriThrough
import FloatLibTests.Exhaustive.PolygammaThrough
import FloatLibTests.Exhaustive.RandomGammaGradThrough
import FloatLibTests.Exhaustive.ZetaThrough

/-!
# Exhaustive checks in Lean's kernel

The modules below evaluate a function in Lean's kernel at the words of the 8-bit formats on its
stated domain, a function of one argument at every word of that domain and one of more
arguments on the listed blocks, and state what follows there. Each takes minutes and several
gigabytes, so the default test target does not build them. Build them with

```bash
FLOATLIB_RUN_EXHAUSTIVE=1 bash tests/verify.sh
```

or `lake -d tests build FloatLibTests.Exhaustive` alone.

| Module of `Exhaustive` | Checked through binary32 | 8-bit formats |
| --- | --- | --- |
| `ErfThrough` | `erf` and `erfc` at every word | all four |
| `ErfInvThrough` | `erfInv` at every word of magnitude below one | all four |
| `ErfcxThrough` | `erfcx` at every word from `-9` on | all four |
| `GammaThrough` | `lgamma` and `digamma` at every word | all four |
| `PolygammaThrough` | `polygamma` of the orders one and two at every word | all four |
| `NdtrThrough` | `ndtr` at every word | all four |
| `NdtriThrough` | `ndtri` at every word between zero and one | all four |
| `BesselJThrough` | `J_0` and `J_1` up to `1024` | all four |
| `BesselIThrough` | `I_0` and `I_1` up to `88` | all four |
| `BesselIeThrough` | the scaled `I_0` and `I_1` up to `128` | all four |
| `IncompleteGammaThrough` | `igamma`, `igammac` on 289 pairs of each format | E4M3, E5M2 |
| `IncompleteGammaGradThrough` | `igammaGradA` on 289 pairs of each format | E4M3, E5M2 |
| `RandomGammaGradThrough` | `randomGammaGrad` on 289 pairs of each format | E4M3, E5M2 |
| `ZetaThrough` | `zeta` on 102 pairs of E4M3 and 238 of E5M2 | E4M3, E5M2 |
| `LogAddExpThrough` | `logAddExp` on 324 pairs of E4M3 and 676 of E5M2 | E4M3, E5M2 |
| `IncompleteBetaThrough` | `betainc` on 575 triples of E4M3 and 588 of E5M2 | E4M3, E5M2 |

`J_1` and `I_1` go through binary64 in some of the formats, as the two modules say. The functions
of two arguments are checked on a block of pairs and `betainc` on a block of triples. The kernel
has a budget for one declaration, so a large check is several statements. Build the modules one
at a time where their memory together is more than is free. The default suite keeps a small
check for each function, in the modules of `Conformance.BinaryInterchange`.
-/
