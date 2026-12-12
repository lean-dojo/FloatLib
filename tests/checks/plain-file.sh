#!/usr/bin/env bash

# Elaborate downstream clients in the library's environment.
#
# The library and its tests are modules, and a module does not load the bodies of the private
# declarations of its imports. A plain file does, so a tactic can behave differently in one.
# `tests/checks/PlainFile.lean` holds statements that have to come out the same in both kinds
# of file. It is elaborated here in the library's environment, and any message fails the check.
# A separate client uses `Real.artanh_tanh` with only `Quantized` imported.
# The Python 3 check reads moved-declarations.txt and tests each historical name with only the
# corresponding module imported. In RestrictedUnfolding.lean, five examples rewrite a term
# exposed by one named definition. In the sixth, `(RationalInterval.neg interval).lo` reduces
# to `-interval.hi`, so `neg_pos.mpr` takes `interval.hi < 0` to the goal. Build the library first.

set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT"

# shellcheck source=tests/lib/lake.sh
source "$ROOT/tests/lib/lake.sh"

for file in tests/checks/PlainFile.lean; do
  if grep -qx 'module' "$file"; then
    printf 'plain-file check failed: %s starts with `module`\n' "$file" >&2
    exit 1
  fi
  if ! messages="$(floatlib_lake env lean "$file" 2>&1)" || [[ -n "$messages" ]]; then
    printf '%s\n' "$messages" >&2
    printf 'plain-file check failed: %s does not elaborate without a message\n' "$file" >&2
    exit 1
  fi
done
printf '%s\n' 'Plain-file check passed.'

floatlib_lake env lean -DwarningAsError=true --stdin <<'LEAN'
module

public import FloatLib.Floats.Interval.Quantized

public theorem quantizedArtanh (value : ℝ) : Real.artanh (Real.tanh value) = value :=
  Real.artanh_tanh value
LEAN
printf '%s\n' 'Quantized single-import check passed.'

floatlib_lake env python3 tests/checks/moved-declarations.py

floatlib_lake env lean -DwarningAsError=true tests/checks/RestrictedUnfolding.lean
printf '%s\n' 'Restricted-unfolding client passed.'

for module in FloatLib.Numerics.Kernel.Bits FloatLib.Numerics.Kernel.Strict \
    FloatLib.Numerics.Packed.Basic FloatLib.Tactic.PositForm; do
  printf 'module\nimport %s\n' "$module" |
    floatlib_lake env env LEAN_PATH="$FLOATLIB_BUILD_DIR/lib/lean" lean -DwarningAsError=true --stdin
done
printf '%s\n' 'Lean-only kernel, packed row and tactic imports passed.'
