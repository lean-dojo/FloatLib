/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Data.Nat.Basic

/-!
# Bounded static storage

Bounded `UInt8`, `UInt16`, `UInt32`, and `UInt64` carriers store exact natural-number encodings.
Callers choose a carrier and prove that the encoding fits both the format bound and the word's
capacity. Those bounds are propositions erased from the runtime carrier, and the packing functions
and their round-trip laws don't depend on the numerical format that uses them.
-/

@[expose] public section

universe u

namespace FloatLib.Numerics.StaticStorage

/-- A primitive carrier whose natural-number view lies below a format-specific bound. -/
abbrev BoundedCode (α : Type u) (toNat : α → Nat) (bound : Nat) :=
  { value : α // toNat value < bound }

namespace BoundedCode

variable {α : Type u} {read : α → Nat} {capacity bound : Nat}

/-- Store an in-range encoding using any encoder that reads back exactly below `capacity`. -/
@[always_inline, inline] def ofNat (encode : Nat → α)
    (read_encode : ∀ {bits}, bits < capacity → read (encode bits) = bits)
    (bits : Nat) (hbound : bits < bound) (hcapacity : bits < capacity) :
    BoundedCode α read bound :=
  ⟨encode bits, by simpa only [read_encode hcapacity] using hbound⟩

/-- Reading the stored word recovers the encoding, not just a residue modulo the capacity. -/
theorem read_ofNat {encode : Nat → α}
    {read_encode : ∀ {bits}, bits < capacity → read (encode bits) = bits}
    {bits : Nat} {hbound : bits < bound} {hcapacity : bits < capacity} :
    read (ofNat encode read_encode bits hbound hcapacity).val = bits :=
  read_encode hcapacity

end BoundedCode

/-- An in-range encoding stored in a `UInt8`. -/
abbrev ByteCode (bound : Nat) := BoundedCode UInt8 UInt8.toNat bound

/-- An in-range encoding stored in a `UInt16`. -/
abbrev Word16Code (bound : Nat) := BoundedCode UInt16 UInt16.toNat bound

/-- An in-range encoding stored in a `UInt32`. -/
abbrev Word32Code (bound : Nat) := BoundedCode UInt32 UInt32.toNat bound

/-- An in-range encoding stored in a `UInt64`. -/
abbrev Word64Code (bound : Nat) := BoundedCode UInt64 UInt64.toNat bound

/-- An encoding below its format bound fits any storage width containing that bound. -/
theorem lt_capacity {bits bound width : Nat}
    (hbits : bits < bound) (bound_le : bound ≤ 2 ^ width) :
    bits < 2 ^ width :=
  lt_of_lt_of_le hbits bound_le

namespace ByteCode

/-- Narrow an in-range encoding to a direct byte carrier. -/
@[always_inline, inline] def ofNat {bound : Nat} (bits : Nat)
    (hbound : bits < bound) (hcapacity : bits < 2 ^ 8) : ByteCode bound :=
  BoundedCode.ofNat UInt8.ofNat UInt8.toNat_ofNat_of_lt' bits hbound hcapacity

/-- Reading a byte immediately after packing returns the supplied encoding. -/
@[simp, grind =] theorem toNat_ofNat {bound bits : Nat}
    (hbound : bits < bound) (hcapacity : bits < 2 ^ 8) :
    (ofNat bits hbound hcapacity).val.toNat = bits :=
  BoundedCode.read_ofNat

end ByteCode

namespace Word16Code

/-- Narrow an in-range encoding to a direct 16-bit carrier. -/
@[always_inline, inline] def ofNat {bound : Nat} (bits : Nat)
    (hbound : bits < bound) (hcapacity : bits < 2 ^ 16) : Word16Code bound :=
  BoundedCode.ofNat UInt16.ofNat UInt16.toNat_ofNat_of_lt' bits hbound hcapacity

/-- Reading a 16-bit word immediately after packing returns the supplied encoding. -/
@[simp, grind =] theorem toNat_ofNat {bound bits : Nat}
    (hbound : bits < bound) (hcapacity : bits < 2 ^ 16) :
    (ofNat bits hbound hcapacity).val.toNat = bits :=
  BoundedCode.read_ofNat

end Word16Code

namespace Word32Code

/-- Narrow an in-range encoding to a direct 32-bit carrier. -/
@[always_inline, inline] def ofNat {bound : Nat} (bits : Nat)
    (hbound : bits < bound) (hcapacity : bits < 2 ^ 32) : Word32Code bound :=
  BoundedCode.ofNat UInt32.ofNat UInt32.toNat_ofNat_of_lt' bits hbound hcapacity

/-- Reading a 32-bit word immediately after packing returns the supplied encoding. -/
@[simp, grind =] theorem toNat_ofNat {bound bits : Nat}
    (hbound : bits < bound) (hcapacity : bits < 2 ^ 32) :
    (ofNat bits hbound hcapacity).val.toNat = bits :=
  BoundedCode.read_ofNat

end Word32Code

namespace Word64Code

/-- Narrow an in-range encoding to a direct 64-bit carrier. -/
@[always_inline, inline] def ofNat {bound : Nat} (bits : Nat)
    (hbound : bits < bound) (hcapacity : bits < 2 ^ 64) : Word64Code bound :=
  BoundedCode.ofNat UInt64.ofNat UInt64.toNat_ofNat_of_lt' bits hbound hcapacity

/-- Reading a 64-bit word immediately after packing returns the supplied encoding. -/
@[simp, grind =] theorem toNat_ofNat {bound bits : Nat}
    (hbound : bits < bound) (hcapacity : bits < 2 ^ 64) :
    (ofNat bits hbound hcapacity).val.toNat = bits :=
  BoundedCode.read_ofNat

end Word64Code

end FloatLib.Numerics.StaticStorage
