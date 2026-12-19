/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Numerics.Refine.Table

/-!
# E2M1, given by its values

The OCP MX FP4 format as a `Refine.Table`, in its own module so that the refinement tests use a
format defined elsewhere, as a client would.
-/

@[expose] public section

namespace FloatLibTests.Fixtures

/-- E2M1 (OCP MX FP4), given by its positive values: `±0`, the subnormal `±1/2`, and six normal
values on each side, with no infinity and no NaN. -/
def e2m1 : FloatLib.Numerics.Refine.Table :=
  FloatLib.Numerics.Refine.Table.symmetric [1 / 2, 1, 3 / 2, 2, 3, 4, 6] (minNormal := some 1)

end FloatLibTests.Fixtures
