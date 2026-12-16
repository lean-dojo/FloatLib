/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.ExecFloat.Backends.Compiled.TinyTable.Generic.Indexing

/-!
# Byte-table lookup certificates

These theorems identify each native array read with the encoded result that generated that entry.
Runtime definitions use the equations to prove that the returned byte is a valid code, and
`Generic.Proof` then shows that the decoded result equals the model operation.
-/

@[expose] public section

namespace FloatLib.Floats.ExecFloat.Backend.TinyTable

universe u

variable {Model : Type u}

/-- A native binary table read returns the encoded model-operation result. -/
theorem uget_binaryTotal
    (encoding : Encoding Model)
    (op : Model → Model → Model) (left right : Code encoding)
    (hindex :
      (binaryByteIndex (radixWord encoding) left.val right.val).toNat <
        (binaryTotal encoding op).size) :
    (binaryTotal encoding op).uget
        (binaryByteIndex (radixWord encoding) left.val right.val)
        hindex =
      UInt8.ofNat
        (encoding.encode
          (op (encoding.decodeCode left) (encoding.decodeCode right))).val := by
  have hidx :
      (binaryByteIndex (radixWord encoding) left.val right.val).toNat =
        left.val.toNat * encoding.radix + right.val.toNat := by
    simpa only [radixWord_toNat] using
      binaryByteIndex_toNat (radixWord encoding) left.val right.val
        (binaryIndex_noOverflow encoding (radixWord encoding)
          (radixWord_toNat encoding) left right)
  rw [uget_eq_get]
  simpa only [binaryTotal, hidx, Encoding.decodeCode] using
    Tabulation.getElem_binary encoding.radix
      (fun x y => UInt8.ofNat (encoding.encode (op (encoding.decode x) (encoding.decode y))).val)
      ⟨left.val.toNat, left.property⟩ ⟨right.val.toNat, right.property⟩
      (by simpa only [binaryTotal, hidx] using hindex)

/-- A native unary table read returns the encoded model-operation result. -/
theorem uget_unaryTotal
    (encoding : Encoding Model) (op : Model → Model) (value : Code encoding)
    (hindex :
      (unaryByteIndex value.val).toNat <
        (unaryTotal encoding op).size) :
    (unaryTotal encoding op).uget
        (unaryByteIndex value.val) hindex =
      UInt8.ofNat
        (encoding.encode (op (encoding.decodeCode value))).val := by
  rw [uget_eq_get]
  unfold unaryTotal at hindex ⊢
  rw [ByteArray.getElem_ofFn]
  simp only [unaryByteIndex_toNat, Encoding.decodeCode]

/-- A native ternary table read returns the encoded model-operation result. -/
theorem uget_ternaryTotal
    (encoding : Encoding Model)
    (op : Model → Model → Model → Model)
    (left right addend : Code encoding)
    (hindex :
      (ternaryByteIndex (radixWord encoding) left.val right.val addend.val).toNat <
        (ternaryTotal encoding op).size) :
    (ternaryTotal encoding op).uget
        (ternaryByteIndex (radixWord encoding) left.val right.val addend.val)
        hindex =
      UInt8.ofNat
        (encoding.encode <|
          op (encoding.decodeCode left) (encoding.decodeCode right)
            (encoding.decodeCode addend)).val := by
  have hword :=
    (ternaryIndex_noOverflow encoding (radixWord encoding)
      (radixWord_toNat encoding) left right addend).2.2.2
  have hidx :
      (ternaryByteIndex (radixWord encoding) left.val right.val addend.val).toNat =
        (left.val.toNat * encoding.radix + right.val.toNat) * encoding.radix +
          addend.val.toNat := by
    simpa only [radixWord_toNat] using
      ternaryByteIndex_toNat (radixWord encoding) left.val right.val addend.val hword
  rw [uget_eq_get]
  simpa only [ternaryTotal, hidx, Encoding.decodeCode] using
    Tabulation.getElem_ternary encoding.radix
      (fun x y z => UInt8.ofNat
        (encoding.encode (op (encoding.decode x) (encoding.decode y) (encoding.decode z))).val)
      ⟨left.val.toNat, left.property⟩ ⟨right.val.toNat, right.property⟩
      ⟨addend.val.toNat, addend.property⟩
      (by simpa only [ternaryTotal, hidx] using hindex)

end FloatLib.Floats.ExecFloat.Backend.TinyTable
