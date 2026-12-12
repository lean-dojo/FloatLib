/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/
module

public import FloatLib.Floats.Formats.DecimalInterchange.DPD.Declet
public import Mathlib.Data.Nat.Basic

/-!
# Round trips for ten-bit decimal declets

Encoding a value below 1000 gives a ten-bit declet, and decoding it recovers all three decimal
digits. In the other direction, re-encoding a decoded ten-bit pattern clears the two high bits
in the all-large-digit case and leaves every other pattern unchanged. These are round trips
between the two functions, not an independent comparison with a reference table.
-/

@[expose] public section

namespace FloatLib.Floats.Formats.DecimalInterchange.DPD

/-- The canonical encoding uses at most ten bits. -/
theorem encodeDeclet_lt (n : Nat) : encodeDeclet n < 1024 := by
  dsimp [encodeDeclet]
  split_ifs <;> omega

/-- Every ten-bit pattern denotes three decimal digits. -/
theorem decodeDeclet_lt (n : Nat) : decodeDeclet n < 1000 := by
  dsimp [decodeDeclet]
  split_ifs <;> omega

/-- Encoding and then decoding preserves every triple of decimal digits. -/
theorem decodeDeclet_encodeDeclet (n : Nat) (h : n < 1000) :
    decodeDeclet (encodeDeclet n) = n := by
  have table : (List.range 1000).all (fun k => decodeDeclet (encodeDeclet k) == k) = true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp table n (List.mem_range.mpr h))

/-- When the five selector bits are all set, re-encoding clears the two high bits.
Every other ten-bit pattern is already canonical. -/
theorem encodeDeclet_decodeDeclet (n : Nat) (h : n < 1024) :
    encodeDeclet (decodeDeclet n) =
      if n / 2 % 8 = 7 ∧ n / 32 % 4 = 3 then n % 256 else n := by
  have table : (List.range 1024).all (fun k => encodeDeclet (decodeDeclet k) ==
      (if k / 2 % 8 = 7 ∧ k / 32 % 4 = 3 then k % 256 else k)) = true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp table n (List.mem_range.mpr h))

end FloatLib.Floats.Formats.DecimalInterchange.DPD
