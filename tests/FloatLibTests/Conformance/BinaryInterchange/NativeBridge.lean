module

public meta import Lean.Elab.Command
public meta import Lean.Compiler.ExternAttr
public meta import Lean.OriginalConstKind
import FloatLib.Floats.Formats.BinaryInterchange.Configured
import FloatLib.Floats.Formats.IEEE754

/-!
# The native bridge table, at both widths

These examples read the same native computation on either side of the adapter. They import only
`FloatLib.Floats.Formats.IEEE754`, the entry point that THEOREMS.md names for the native bridge, so
every theorem of the table is available there and not only with the `roundoff` rules. For an
unsigned destination only the intermediate integer has a FloatLib specification: the final clamp
is Lean's.
For each opaque call we check the declaration and input round trip, not a software result.
The descriptor-level examples distinguish word equality from equality after canonicalizing NaNs.
A wide-fraction example shows that scientific conversion can disagree outside the proved bound.
-/

namespace FloatLibTests.Conformance.BinaryInterchange.NativeBridge

open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics FloatLib.Numerics.Representations

meta def replaceParts (parts : List (String × String)) : Lean.Name → Lean.Name
  | .str parent part => .str (replaceParts parts parent) ((parts.lookup part).getD part)
  | name => name

/-- Elaborate a client at both widths. `bridge` names its law; `Carrier`, `Target`, `descriptor`,
`Word`, `readNative`, `packNative`, `toNative`, `fromWord` and `readWord` select its types and
adapters by name component. -/
local macro "native_pair " single:ident double:ident " => " body:command : command => do
  let specialize (law : Lean.Name) (single : Bool) := body.raw.rewriteBottomUp fun node => Id.run do
    unless node.isIdent do return node
    let name := node.getId.eraseMacroScopes
    if name == `bridge then return Lean.mkIdentFrom node law
    let cases := [("Carrier", "Float32", "Float"), ("Target", "Binary32", "Binary64"),
      ("descriptor", "binary32", "binary64"), ("readNative", "ofFloat32", "ofFloat"),
      ("packNative", "ofFloat32Model", "ofFloatModel"), ("toNative", "toFloat32", "toFloat"),
      ("Word", "UInt32", "UInt64"), ("fromWord", "ofBits32", "ofBits64"),
      ("readWord", "toBits32", "toBits64")]
    let parts := cases.map fun (key, left, right) => (key, if single then left else right)
    let specialized := replaceParts parts name
    return if specialized == name then node else Lean.mkIdentFrom node specialized
  return ⟨Lean.mkNullNode #[specialize single.getId.eraseMacroScopes true,
    specialize double.getId.eraseMacroScopes false]⟩

native_pair Model.toModel_ofFloat32Model Model.toModel_ofFloatModel =>
  example (value : Carrier.Model) : Model.toModel (Model.packNative value) = value.unpack :=
    bridge value

native_pair Model.ofFloat32Model_pack Model.ofFloatModel_pack =>
  example (value : Float.Model.UnpackedFloat) : Model.packNative (Carrier.Model.pack value) =
      Model.ofModel FloatFormat.descriptor value := bridge value

native_pair toModel_ofFloat32_nan toModel_ofFloat_nan =>
  example : toModel (readNative Carrier.nan : Target) = Model.canonicalNaN FloatFormat.descriptor :=
    bridge

native_pair toModel_ofFloat32_inf toModel_ofFloat_inf =>
  example : toModel (readNative Carrier.inf : Target) = Model.posInf FloatFormat.descriptor :=
    bridge

set_option linter.style.whitespace false in -- it misreads `s!` strings and quotations here
local macro "operation_pair " single:ident double:ident native:ident soft:ident
    " (" args:ident+ ")" : command => do
  let imported ← args.mapM fun arg => `((readNative $arg : Target))
  `(native_pair $single $double =>
      example ($args* : Carrier) : (readNative ($native $args*) : Target) = $soft $imported* :=
        bridge $args*)

operation_pair ofFloat32_add ofFloat_add Carrier.add HAdd.hAdd (x y)
operation_pair ofFloat32_mul ofFloat_mul Carrier.mul HMul.hMul (x y)
operation_pair ofFloat32_div ofFloat_div Carrier.div HDiv.hDiv (x y)
operation_pair ofFloat32_sqrt ofFloat_sqrt Carrier.sqrt ExecFloat.sqrt (x)
operation_pair ofFloat32_fma ofFloat_fma Carrier.fma fma (x y z)
operation_pair ofFloat32_abs ofFloat_abs Carrier.abs abs (x)
operation_pair ofFloat32_minimum ofFloat_minimum Carrier.minimum minimum (x y)
operation_pair ofFloat32_maximum ofFloat_maximum Carrier.maximum maximum (x y)
operation_pair ofFloat32_minimumNumber ofFloat_minimumNumber
  Carrier.minimumNumber minimumNumber (x y)
operation_pair ofFloat32_maximumNumber ofFloat_maximumNumber
  Carrier.maximumNumber maximumNumber (x y)

native_pair toModel_ofFloat32_sub toModel_ofFloat_sub =>
  example (x y : Carrier) : toModel (readNative (x - y) : Target) = Model.canonicalizeModel
      (Model.sub (toModel (readNative x : Target)) (toModel (readNative y : Target))) := bridge x y

native_pair ofFloat32_sub_of_isFinite ofFloat_sub_of_isFinite =>
  example (x y : Carrier) (hx : x.isFinite = true) (hy : y.isFinite = true) :
      (readNative (x - y) : Target) = readNative x - readNative y := bridge x y hx hy

native_pair toModel_ofFloat32_neg toModel_ofFloat_neg =>
  example (x : Carrier) : toModel (readNative (-x) : Target) =
      Model.canonicalizeModel (Model.neg (toModel (readNative x : Target))) := bridge x

native_pair compare_ofFloat32 compare_ofFloat =>
  example (x y : Carrier) : Model.compare (toModel (readNative x : Target))
      (toModel (readNative y : Target)) = x.toModel.compare y.toModel := bridge x y

native_pair ofFloat32_lt_iff ofFloat_lt_iff =>
  example (x y : Carrier) (h : x < y) : (readNative x : Target) < readNative y := (bridge x y).2 h

native_pair ofFloat32_le_iff ofFloat_le_iff =>
  example (x y : Carrier) (h : x ≤ y) : (readNative x : Target) ≤ readNative y := (bridge x y).2 h

native_pair ofFloat32_beq ofFloat_beq =>
  example (x y : Carrier) : ((readNative x : Target) == readNative y) = (x == y) := bridge x y

native_pair ofFloat32_injective ofFloat_injective =>
  example (x y : Carrier) : decide ((readNative x : Target) = readNative y) = decide (x = y) :=
    decide_eq_decide.mpr ⟨fun h => bridge h, congrArg (fun value => (readNative value : Target))⟩

native_pair isFinite_ofFloat32 isFinite_ofFloat =>
  example (x : Carrier) : isFinite (readNative x : Target) = x.isFinite := bridge x

native_pair isInfinite_ofFloat32 isInfinite_ofFloat =>
  example (x : Carrier) : isInfinite (readNative x : Target) = x.isInf := bridge x

native_pair isNaN_ofFloat32 isNaN_ofFloat =>
  example (x : Carrier) : isNaN (readNative x : Target) = x.isNaN := bridge x

native_pair toModel_ofFloat32_ofBits toModel_ofFloat_ofBits =>
  example (raw : Word) : toModel (readNative (Carrier.ofBits raw) : Target) =
      Model.canonicalizeModel (toModel (fromWord raw)) := bridge raw

native_pair toBits32_ofFloat32 toBits64_ofFloat =>
  example (x : Carrier) : readWord (readNative x : Target) = x.toBits := bridge x

native_pair toModel_ofFloat32_ofInt toModel_ofFloat_ofInt =>
  example (n : Int) : toModel (readNative (Carrier.ofInt n) : Target) =
      Model.roundDyadic FloatFormat.descriptor (Dyadic.ofScaledInt n 0) := bridge n

native_pair toModel_ofFloat32_convertFromInt32 toModel_ofFloat_convertFromInt =>
  example (n : Int) : toModel (readNative (Int.toNative n) : Target) =
      Model.roundDyadic FloatFormat.descriptor (Dyadic.ofScaledInt n 0) := bridge n

native_pair toModel_ofFloat32_ofNat toModel_ofFloat_ofNat =>
  example (n : Nat) : toModel (readNative (Carrier.ofNat n) : Target) =
      Model.roundRat FloatFormat.descriptor false n 1 := bridge n

native_pair ofFloat32_ofScientific ofFloat_ofScientific =>
  example (m : Nat) (s : Bool) (e : Nat) : (readNative (Carrier.ofScientific m s e) : Target) =
      OfScientific.ofScientific m s e := bridge m s e

set_option linter.style.whitespace false in -- it misreads `s!` strings and quotations here
local macro "unsigned_pair " type:ident single:ident double:ident : command => do
  let source := Lean.mkIdent (type.getId ++ `toNative)
  let target := Lean.mkIdent (`Carrier ++ Lean.Name.mkSimple s!"to{type.getId}")
  let clamp := Lean.mkIdent (type.getId ++ `ofNatClamp)
  let size := Lean.mkIdent (type.getId ++ `size)
  `(section
      native_pair $single $double =>
        example (n : $type) : toModel (readNative ($source n) : Target) =
            Model.ofRat FloatFormat.descriptor (n.toNat : ℚ) := bridge n
      native_pair Model.toInt_toModel_eq Model.toInt_toModel_eq =>
        example (x : Carrier) : $target x = $clamp (match Model.exactValue
            (toModel (readNative x : Target)) with
          | .finite d => Model.roundDyadicToInt .towardZero d
          | .infinity negative => if negative then 0 else ($size - 1 : Int)
          | .nan .. => 0).toNat := by
          exact congrArg (fun n : Int => $clamp n.toNat)
            (bridge (fmt := FloatFormat.descriptor) (by decide) (toModel (readNative x : Target))
              0 ($size - 1))
    end)

unsigned_pair UInt8 toModel_ofFloat32_ofUInt8 toModel_ofFloat_ofUInt8
unsigned_pair UInt16 toModel_ofFloat32_ofUInt16 toModel_ofFloat_ofUInt16
unsigned_pair UInt32 toModel_ofFloat32_ofUInt32 toModel_ofFloat_ofUInt32
unsigned_pair UInt64 toModel_ofFloat32_ofUInt64 toModel_ofFloat_ofUInt64
unsigned_pair USize toModel_ofFloat32_ofUSize toModel_ofFloat_ofUSize

set_option linter.style.whitespace false in -- it misreads `s!` strings and quotations here
local macro "signed_pair " type:ident width:term:max from32:ident from64:ident
    to32:ident to64:ident : command => do
  let source := Lean.mkIdent (type.getId ++ `toNative)
  let target := Lean.mkIdent (`Carrier ++ Lean.Name.mkSimple s!"to{type.getId}")
  `(section
      native_pair $from32 $from64 =>
        example (n : $type) : toModel (readNative ($source n) : Target) =
            ExecDType.convertFromInt FloatFormat.descriptor (⟨n.toBitVec⟩ : FixedInt $width)
              .nearest := bridge n
      native_pair $to32 $to64 =>
        example (x : Carrier) : (⟨($target x).toBitVec⟩ : FixedInt $width) =
            ExecDType.convertToIntegerExactSaturating $width (toModel (readNative x : Target)) :=
          bridge x
    end)

signed_pair Int8 8 toModel_ofFloat32_int8ToFloat32 toModel_ofFloat_int8ToFloat
  float32ToInt8_eq_convertToIntegerExactSaturating
  convertToIntegerExact8_eq_convertToIntegerExactSaturating
signed_pair Int16 16 toModel_ofFloat32_int16ToFloat32 toModel_ofFloat_int16ToFloat
  float32ToInt16_eq_convertToIntegerExactSaturating
  convertToIntegerExact16_eq_convertToIntegerExactSaturating
signed_pair Int32 32 toModel_ofFloat32_int32ToFloat32 toModel_ofFloat_int32ToFloat
  float32ToInt32_eq_convertToIntegerExactSaturating
  convertToIntegerExact32_eq_convertToIntegerExactSaturating
signed_pair Int64 64 toModel_ofFloat32_int64ToFloat32 toModel_ofFloat_int64ToFloat
  float32ToInt64_eq_convertToIntegerExactSaturating
  convertToIntegerExact64_eq_convertToIntegerExactSaturating
signed_pair ISize System.Platform.numBits
  toModel_ofFloat32_iSizeToFloat32 toModel_ofFloat_iSizeToFloat
  float32ToISize_eq_convertToIntegerExactSaturating floatToISize_eq_convertToIntegerExactSaturating

section

variable {fmt : FloatFormat} (hfmt : fmt.isIEEE = true)

local macro "check_rounding " law:ident soft:ident logical:ident " (" xs:ident+ ")" : command => do
  let args ← xs.mapM fun x => `((Model.toModel $x))
  `(example ($xs* : Model fmt) : Model.canonicalizeModel ($soft $xs*) =
      Model.ofModel fmt ($logical fmt.toModel $args*) := $law hfmt $xs*)

check_rounding Model.canonicalizeModel_add_eq_model Model.add Float.Model.UnpackedFloat.add (x y)
check_rounding Model.canonicalizeModel_sub_eq_model Model.sub Float.Model.UnpackedFloat.sub (x y)
check_rounding Model.canonicalizeModel_mul_eq_model Model.mul Float.Model.UnpackedFloat.mul (x y)
check_rounding Model.canonicalizeModel_div_eq_model Model.div Float.Model.UnpackedFloat.div (x y)
check_rounding Model.canonicalizeModel_fma_eq_model Model.fma Float.Model.UnpackedFloat.fma (x y z)
check_rounding Model.canonicalizeModel_sqrt_eq_model Model.sqrt Float.Model.UnpackedFloat.sqrt (x)

local macro "check_words " law:ident soft:ident logical:ident " (" xs:ident+ ")" : command => do
  let words ← xs.mapM fun x => `((Model.ofModel fmt $x))
  let args ← words.mapM fun word => `((Model.toModel $word))
  let fixed ← xs.mapM fun x => `((Model.isModelCanonical_ofModel fmt $x))
  `(example ($xs* : Float.Model.UnpackedFloat) : $soft $words* =
      Model.ofModel fmt ($logical fmt.toModel $args*) := $law hfmt $fixed*)

check_words Model.add_eq_ofModel_add Model.add Float.Model.UnpackedFloat.add (x y)
check_words Model.mul_eq_ofModel_mul Model.mul Float.Model.UnpackedFloat.mul (x y)
check_words Model.div_eq_ofModel_div Model.div Float.Model.UnpackedFloat.div (x y)
check_words Model.fma_eq_ofModel_fma Model.fma Float.Model.UnpackedFloat.fma (x y z)
check_words Model.sqrt_eq_ofModel_sqrt Model.sqrt Float.Model.UnpackedFloat.sqrt (x)

example (left right : Model fmt) (hleft : Model.IsModelCanonical left)
    (hright : Model.isNaN right = false) : Model.sub left right = Model.ofModel fmt
    (Float.Model.UnpackedFloat.sub fmt.toModel (Model.toModel left) (Model.toModel right)) :=
  Model.sub_eq_ofModel_sub_of_not_isNaN_right hfmt hleft hright

example : let fmt := FloatFormat.binary16
    let difference := Model.sub (Model.posZero fmt) (Model.canonicalNaN fmt)
    difference.bits.toNat = 0xfe00 ∧ (Model.canonicalizeModel difference).bits.toNat = 0x7e00 :=
  by decide +kernel

example (x y : Model fmt) : (Model.toModel x).compare (Model.toModel y) = Model.compare x y :=
  Model.compare_toModel hfmt x y

example (x : Model fmt) : Model.toModel (Model.neg x) = (Model.toModel x).neg :=
  Model.toModel_neg hfmt x

example (x : Model fmt) : (Model.toModel x).isFinite = Model.isFinite x ∧
    (Model.toModel x).isInf = Model.isInfinite x ∧ (Model.toModel x).isNaN = Model.isNaN x :=
  ⟨Model.isFinite_toModel hfmt x, Model.isInf_toModel hfmt x, Model.isNaN_toModel hfmt x⟩

example (x : Model fmt) (hx : Model.IsModelCanonical x) : Model.abs x =
    Model.ofModel fmt (Model.toModel x).abs := Model.abs_eq_ofModel_abs hfmt hx

local macro "check_canonical " bridge:ident soft:ident logical:ident : command =>
  `(example (x y : Model fmt) (hx : Model.IsModelCanonical x) (hy : Model.IsModelCanonical y) :
      $soft x y = Model.ofModel fmt ($logical (Model.toModel x) (Model.toModel y)) :=
      $bridge hfmt hx hy)

check_canonical Model.minimum_eq_ofModel_minimum Model.minimum Float.Model.UnpackedFloat.minimum
check_canonical Model.maximum_eq_ofModel_maximum Model.maximum Float.Model.UnpackedFloat.maximum
check_canonical Model.minimumNumber_eq_ofModel_minimumNumber Model.minimumNumber
  Float.Model.UnpackedFloat.minimumNumber
check_canonical Model.maximumNumber_eq_ofModel_maximumNumber Model.maximumNumber
  Float.Model.UnpackedFloat.maximumNumber

example (n : Int) : Model.ofModel fmt (Float.Model.UnpackedFloat.ofInt fmt.toModel n) =
    Model.roundDyadic fmt (Dyadic.ofScaledInt n 0) :=
  Model.ofModel_ofInt_eq_roundDyadic fmt hfmt n

example {width : Nat} (n : FixedInt width) :
    Model.ofModel fmt (Float.Model.UnpackedFloat.ofInt fmt.toModel n.toInt) =
      ExecDType.convertFromInt fmt n .nearest := Model.ofModel_ofInt_eq_convertFromInt fmt hfmt n

example (n : Nat) : Model.ofModel fmt (Float.Model.UnpackedFloat.ofNat fmt.toModel n) =
    Model.ofRat fmt (n : ℚ) := Model.ofModel_ofNat_eq_ofRat hfmt n

example (width : Nat) (x : Model fmt) : ExecDType.convertToIntegerExactSaturating width x =
    FixedInt.ofIntSaturating ((Model.toModel x).toInt (FixedInt.minValue width)
      (FixedInt.maxValue width)) :=
  ExecDType.convertToIntegerExactSaturating_eq_ofIntSaturating_toModel hfmt x

example (hwide : fmt.fracWidth ≤ 2 * 2 ^ fmt.expWidth) (m : Nat) (e : Int) :
    Model.ofModel fmt (Float.Model.UnpackedFloat.ofScientific fmt.toModel m e) =
      Model.ofRat fmt ((m : ℚ) * 10 ^ e) := Model.ofModel_ofScientific hfmt hwide m e

end

abbrev wideFraction := FloatFormat.ieee 2 32

/-- Without the width bound, scientific import can round differently; this is not a converse. -/
example : wideFraction.isIEEE = true ∧
    (Model.ofModel wideFraction
      (Float.Model.UnpackedFloat.ofScientific wideFraction.toModel 1 (-5))).bits.toNat = 0 ∧
    (Model.ofRat wideFraction (1 / 100000)).bits.toNat = 42950 := by decide +kernel

local elab "require_opaque_extern " decl:ident : command => do
  let name := decl.getId.eraseMacroScopes
  let env ← Lean.getEnv
  unless Lean.getOriginalConstKind? env name == some .opaque && Lean.isExtern env name do
    throwErrorAt decl "expected a native opaque declaration with an extern implementation"

local macro "check_opaque " single:ident ", " double:ident : command =>
  `(section
      require_opaque_extern $single
      require_opaque_extern $double
      example (value : Float32) : $single (toFloat32 (ofFloat32 value : Binary32)) =
          $single value := congrArg $single (toFloat32_ofFloat32 value)
      example (value : Float) : $double (toFloat (ofFloat value : Binary64)) =
          $double value := congrArg $double (toFloat_ofFloat value)
    end)

local macro "check_opaque_binary " single:ident ", " double:ident : command =>
  `(section
      require_opaque_extern $single
      require_opaque_extern $double
      example (x y : Float32) : $single (toFloat32 (ofFloat32 x : Binary32))
          (toFloat32 (ofFloat32 y : Binary32)) = $single x y := by
        rw [toFloat32_ofFloat32, toFloat32_ofFloat32]
      example (x y : Float) : $double (toFloat (ofFloat x : Binary64))
          (toFloat (ofFloat y : Binary64)) = $double x y := by
        rw [toFloat_ofFloat, toFloat_ofFloat]
    end)

check_opaque Float32.acos, Float.acos
check_opaque Float32.acosh, Float.acosh
check_opaque Float32.asin, Float.asin
check_opaque Float32.asinh, Float.asinh
check_opaque Float32.atan, Float.atan
check_opaque_binary Float32.atan2, Float.atan2
check_opaque Float32.atanh, Float.atanh
check_opaque Float32.cbrt, Float.cbrt
check_opaque Float32.ceil, Float.ceil
check_opaque Float32.cos, Float.cos
check_opaque Float32.cosh, Float.cosh
check_opaque Float32.exp, Float.exp
check_opaque Float32.exp2, Float.exp2
check_opaque Float32.floor, Float.floor
check_opaque Float32.frExp, Float.frExp
check_opaque Float32.log, Float.log
check_opaque Float32.log10, Float.log10
check_opaque Float32.log2, Float.log2
check_opaque_binary Float32.pow, Float.pow
check_opaque Float32.round, Float.round
check_opaque Float32.scaleB, Float.scaleB
check_opaque Float32.sin, Float.sin
check_opaque Float32.sinh, Float.sinh
check_opaque Float32.tan, Float.tan
check_opaque Float32.tanh, Float.tanh
check_opaque Float32.toString, Float.toString
check_opaque Float32.toFloat, Float.toFloat32

end FloatLibTests.Conformance.BinaryInterchange.NativeBridge
