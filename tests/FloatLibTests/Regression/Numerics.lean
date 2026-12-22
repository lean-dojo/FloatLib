/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.Recommended.Runtime
public import FloatLib.Floats.Formats.FixedPoint.Embedded.Constant
public import FloatLib.Floats.Formats.P3109.Functions.Runtime
public import FloatLib.Numerics.Exact.DecimalText.Precision
public import FloatLib.Numerics.Exact.HexText.Runtime
public import FloatLib.Numerics.Exact.Hyperbolic.Runtime
public import FloatLib.Numerics.Exact.Product.Angle
public import FloatLib.Numerics.Exact.Softplus.Runtime
public import FloatLib.Numerics.Exact.Tanh.Prepared
public import FloatLibTests.Accounting

/-!
# Accuracy and cost of the exact numerics at extreme arguments

These checks run compiled code of the format-independent layer at extreme inputs, where the
accuracy and the cost of an evaluation depend on how the comparators and enclosures are built.
The expected orderings come from
mpmath at 60,000 bits, and the P3109 results from rounding `log (1 + exp x)` to a power of two by
hand.

* `trigBounds?` at point angles next to a multiple of `π / 2`: the binary64 worst case of Muller,
  the binary64 neighbour of `π`, `355 / 226`, `355 / 113`, a convergent of `7 π / 2` and two angles
  within `2 ^ -71` and `2 ^ -40` of `π / 2`, with two controls. Each enclosure is at most
  `2 ^ -(precision - 2)` times its smaller endpoint magnitude wide and meets a bracket of the value
  with 128 significant bits from mpmath, so a narrow enclosure of another value fails.
* Softplus at `-745` and `-2000` against boundaries of 64 significant bits on both sides
  of the value and at its midpoint, at `745` and `2000` against the same boundaries of
  `softplus x - x`, at `745` and `-745` against boundaries of about 3,600 significant bits on both
  sides and at the midpoint, which only the search along `Softplus.ladder` decides, P3109
  `Softplus` at `-256` and `-1024` in the signed extended format with 16 bits and one
  significand bit, and at `-50` in the signed extended format with 1012 bits and 1000 significand
  bits.
* Hyperbolic sine and cosine at `710` and `11356` against boundaries of 113 significant
  bits, the cells of binary128 values.
* The imaginary part of `tanh (a + i b)` at `a = 116596736 / 103081` and at `a = 1500`, whose
  `exp (-2 a)` lies thousands of bits below one, against boundaries of 64 significant bits.
* Exact text: a zero significand with an exponent beyond `2 ^ 32`, decimal or hexadecimal, parses
  to zero, by `DecimalText.parse`, by the fixed-point scanner and by the fixed-point constant
  parser, and one significant digit of `1e(10^9)` and of `2 ^ (4 * 10^9)` is found without forming
  the power.
* Binary128 `sinh` and `cosh` at `11356`, `tanh` at `1024.33`, `exp2` at `9000.33` and `exp10` at
  `3000.33`, correctly rounded by their public path with the enclosure hint.

`check numerics` runs the groups. A group fails when a result is wrong or when it takes more than
`budget` milliseconds. Each group takes well under a second: the comparators decide these cases in
the logarithm domain or on binary-grid exponentials, the enclosure hint takes its exponentials from
the binary grid, and the text conversions skip the powers they do not need.
-/

@[expose] public section

-- Keep regression computations in their requested suite rather than module initialization.
set_option compiler.extract_closed false

namespace FloatLibTests.Regression.Numerics

open FloatLib.Numerics
open FloatLibTests.Accounting

/-- The time budget of a group, in milliseconds. -/
def budget : Nat := 5000

/-- `m * 2 ^ e`. -/
def scaled (m : Nat) (e : Int) : ℚ := m * 2 ^ e

/-- A natural number written in decimal, in pieces that keep the lines short. -/
def digits (pieces : List String) : Nat := (String.join pieces).toNat!

/--
An enclosure that excludes zero and is at most `2 ^ -bits` times its smaller endpoint magnitude
wide: at least `bits` correct bits relative to the enclosed value.
-/
def relativeBits (bits : Nat) : Option RationalInterval → Bool
  | some interval =>
    (0 < interval.lo || interval.hi < 0) &&
      decide ((interval.hi - interval.lo) * 2 ^ bits ≤ min |interval.lo| |interval.hi|)
  | none => false

/--
Whether an enclosure meets the bracket `[m * 2 ^ e, (m + 1) * 2 ^ e]`. When the bracket holds the
value, every enclosure of the value meets it, and an enclosure of another value that is narrower
than their distance misses it.
-/
def meets (m e : ℤ) : Option RationalInterval → Bool
  | some interval =>
    decide (interval.lo ≤ ((m + 1 : ℤ) : ℚ) * 2 ^ e) && decide ((m : ℚ) * 2 ^ e ≤ interval.hi)
  | none => false

open ProductComparison in
/--
Point angles next to multiples of `π / 2`, each with a precision and the bracket `(m, e)` of its
sine or cosine for `meets`, with 128 significant bits, from mpmath at 4,000 and 8,000 bits.
-/
def trigCases : List (Trig × ℚ × Nat × ℤ × ℤ) :=
  let muller : ℚ := 6381956970095103 * 2 ^ 797
  let nearPi : ℚ := 884279719003555 / 2 ^ 48
  let above : ℚ := 14835751850141947581206 / 2 ^ 73
  let below : ℚ := 3454217652356 / 2 ^ 41
  let convergent : ℚ := 123286235792273186664 / 11212350766590416513
  [ (.cos, muller, 24, -183886358482400240371077081994686322730, -188)
  , (.cos, muller, 53, -183886358482400240371077081994686322730, -188)
  , (.cos, muller, 113, -183886358482400240371077081994686322730, -188)
  , (.sin, nearPi, 53, 187676575882900256570968116909192212854, -180)
  , (.cos, 355 / 226, 53, -190369286667958787749707487673306038982, -150)
  , (.sin, 355 / 113, 53, -190369286667957094340359528688621418945, -149)
  , (.cos, above, 64, -246724732659596690029765352789241990142, -199)
  , (.cos, below, 32, 278496174855206830971073501667740479936, -168)
  , (.cos, convergent, 53, 205930770237072689291264174104564436548, -255)
  , (.cos, convergent, 113, 205930770237072689291264174104564436548, -255)
  , (.cos, 10 ^ 30, 53, -338897824122665356667895317622211890109, -128)
  , (.sin, 1 / 2 ^ 1000, 53, 340282366920938463463374607431768211455, -1128) ]

open ProductComparison in
/-- The cases of `trigCases` whose enclosure by `bounds` has fewer than `precision - 2` relative
bits or misses the bracket of the value. -/
def trigCaseFailures (bounds : Trig → RationalInterval → Nat → Option RationalInterval) : Nat :=
  countWhereFailures trigCases fun (trig, x, precision, m, e) =>
    let enclosure := bounds trig ⟨x, x⟩ precision
    relativeBits (precision - 2) enclosure && meets m e enclosure

open ProductComparison in
/-- Point angles next to multiples of `π / 2` keep about `precision` correct relative bits. -/
def trigFailures : Thunk Nat := ⟨fun _ => trigCaseFailures trigBounds?⟩

/-- Softplus orderings: argument, boundary and the ordering of Softplus against the boundary. -/
def softplusCases : List (ℚ × ℚ × Ordering) :=
  [ (-745, scaled 10537705272467375835 (-1138), .gt)
  , (-745, scaled 10537705272467375836 (-1138), .lt)
  , (-745, scaled 21075410544934751671 (-1139), .gt)
  , (-2000, scaled 14076458574363868843 (-2949), .gt)
  , (-2000, scaled 14076458574363868844 (-2949), .lt)
  , (-2000, scaled 28152917148727737687 (-2950), .lt)
  , (745, 745 + scaled 10537705272467375835 (-1138), .gt)
  , (745, 745 + scaled 10537705272467375836 (-1138), .lt)
  , (745, 745 + scaled 21075410544934751671 (-1139), .gt)
  , (2000, 2000 + scaled 14076458574363868843 (-2949), .gt)
  , (2000, 2000 + scaled 14076458574363868844 (-2949), .lt)
  , (2000, 2000 + scaled 28152917148727737687 (-2950), .lt) ]

/-- `⌊softplus 745 * 2 ^ 3600⌋`, from mpmath. -/
def band745 : Nat :=
  digits
    ["3803125553184749465079577775418370030475744868135524704887669019389040534112966961022655",
     "9811575820757847968055410303342749554254527523309274477128597399822515174168967162366487",
     "3246769474205644199453035172393858075572257593205140084273190273848533071214093269046814",
     "5867905908519929272123228182908199214016059866230655831726100563572612845090293115873176",
     "8049703224894240157724818535898704330445939993482176256043721917688662261882270904116942",
     "4255189759349727478332974886862769335289657068592021826746201282240301522812423883830172",
     "5717250689973877638550668480108305525406860877998619907682572660873542146991272089145960",
     "8583346931485630942051919467196910157301011572180924881972104590226448893773696269478999",
     "2808976986436948073297585062106022435468784915640993744772706036750001315173821001894365",
     "2003100620368696933406249680628768977121530428441952551326909827738021627432553655513727",
     "2952102170090030947918118727243206854567726749867984896270711779197894604108656095889310",
     "9179421369244171884520223732725936579238584179594038438616403165242747404959571746748265",
     "0753957240623432129077339563108"]

/-- `⌊softplus (-745) * 2 ^ 4674⌋`, from mpmath: 3600 significant bits. -/
def bandMinus745 : Nat :=
  digits
    ["2916155749137882663970164040185219154536086994220776426867061769158482458220370651883642",
     "4958095237590841499202425746552436833158994739372669955408571897742355584572365167664500",
     "3279791580397248125194034101769237760683341478336671784279248138750896784075421470945926",
     "1524256179476361070185699602276428308973282897203337333107033311209355886028321128311026",
     "3219002008165307420785552750506243680695694202723478947856179757778688064514196750282755",
     "9667651060458413784413682101292199258433061959654425032384313540520940868238252153884064",
     "8050031420171750274012540279554630705359117788289827517296872058422980235843556063031877",
     "7297991933757237756165662752468991990208802267269764655179995777328259026820030640657706",
     "8141083416157876869553334759579786717269640295817884268061300106239993237564751541394379",
     "8961223294130569575611386180590050252115534705000502378897996565149640250621856264554388",
     "5481130807459630344479684975466023145646385337991355352593153050598247778584135332581454",
     "3667807125599668886698840399987354173163604301803368510990218999048570356781858596946210",
     "2571076573850804524860834687"]

/--
Softplus against boundaries within about `2 ^ -3600` of its value, below, above and at the
midpoint, with the orderings from mpmath. They lie in the band of `Softplus.bracket?`.
-/
def bandCases : List (ℚ × ℚ × Ordering) :=
  [ (745, scaled band745 (-3600), .gt)
  , (745, scaled (band745 + 1) (-3600), .lt)
  , (745, scaled (2 * band745 + 1) (-3601), .gt)
  , (-745, scaled bandMinus745 (-4674), .gt)
  , (-745, scaled (bandMinus745 + 1) (-4674), .lt)
  , (-745, scaled (2 * bandMinus745 + 1) (-4675), .lt) ]

open FloatLib.Floats.Formats.P3109 in
/-- The signed extended P3109 format with 16 bits and one significand bit. -/
def p3109Format : Format := ⟨16, 1, .signed, .extended, by decide, by decide, by decide⟩

open FloatLib.Floats.Formats.P3109 in
/-- The signed extended P3109 format with 1012 bits and 1000 significand bits. -/
def wideFormat : Format := ⟨1012, 1000, .signed, .extended, by decide, by decide, by decide⟩

/-- `softplus (-50)` rounded to 1000 significant bits, nearest-even, from mpmath: the significand
of `m * 2 ^ -1072`. -/
def wideSoftplus : Nat :=
  digits
    ["9759582882350743260362765963569542419091902038327254149698505416978031934851341478579325",
     "5220939297543384457014789621860816824154077747996454500931376119681567732254093062928903",
     "3593089861810295415464181957525909670742678736864144900393792510982648369492869788866539",
     "1969263785886952551879086152472963022"]

open FloatLib.Floats.Formats.P3109 in
/-- Softplus far from zero, by the comparator and by P3109 `Softplus` of `p3109Format` and of
`wideFormat`. -/
def softplusFailures : Thunk Nat := ⟨fun _ =>
  let p3109 : List (ℚ × Int) := [(-256, -369), (-1024, -1477)]
  countWhereFailures (softplusCases ++ bandCases) (fun (x, boundary, expected) =>
      Softplus.compare x boundary == expected) +
    countWhereFailures p3109 (fun (x, exponent) =>
      match Functions.value p3109Format {} (.finite (.softplus x)) with
      | .finite value => value.toRat == 2 ^ exponent
      | _ => false) +
    countFailures
      [ match Functions.value wideFormat {} (.finite (.softplus (-50))) with
        | .finite value => value.toRat == scaled wideSoftplus (-1072)
        | _ => false ]⟩

/-- Hyperbolic orderings: argument, boundary and the orderings of `sinh` and `cosh` against it. -/
def hyperbolicCases : List (ℚ × ℚ × Ordering) :=
  [ (710, scaled 6452471660138537344888177599154588 911, .gt)
  , (710, scaled 6452471660138537344888177599154589 911, .lt)
  , (710, scaled 12904943320277074689776355198309177 910, .gt)
  , (11356, scaled 6152860159700074844159556964990454 16270, .gt)
  , (11356, scaled 6152860159700074844159556964990455 16270, .lt)
  , (11356, scaled 12305720319400149688319113929980909 16269, .gt) ]

/-- Hyperbolic sine and cosine near the top of binary128, against cells of binary128 values. -/
def hyperbolicFailures : Thunk Nat := ⟨fun _ =>
  countWhereFailures hyperbolicCases fun (x, boundary, expected) =>
    HyperbolicComparison.compareSinh x boundary == expected &&
      HyperbolicComparison.compareCosh x boundary == expected &&
      HyperbolicComparison.compareCosh (-x) boundary == expected⟩

/-- Imaginary parts of `tanh (a + i b)`: `a`, `b`, boundary and the ordering against it. -/
def tanhCases : List (ℚ × ℚ × ℚ × Ordering) :=
  let a : ℚ := 116596736 / 103081
  let b : ℚ := -7066360623119891 / 2 ^ 42
  [ (a, b, -scaled 9579828512228670810 (-3327), .lt)
  , (a, b, -scaled 9579828512228670811 (-3327), .gt)
  , (a, b, -scaled 19159657024457341621 (-3328), .gt)
  , (1500, 1 / 3, scaled 10753343524441989930 (-4391), .gt)
  , (1500, 1 / 3, scaled 10753343524441989931 (-4391), .lt)
  , (1500, 1 / 3, scaled 21506687048883979861 (-4392), .gt) ]

/-- The imaginary part of `tanh (a + i b)` far from the real axis, where `exp (-2 a)` is tiny. -/
def tanhFailures : Thunk Nat := ⟨fun _ =>
  countWhereFailures tanhCases fun (a, b, boundary, expected) =>
    if ha : a ≠ 0 then TanhComparison.compareIm a b 0 ha boundary == expected else false⟩

/-- Rounding of a magnitude toward zero, the callback of the significant-digit checks. -/
def floorMagnitude (_ : Bool) (q : ℚ) : Nat := q.num.natAbs / q.den

open FloatLib.Floats.Formats.FixedPoint.Embedded in
/-- Zero at exponents beyond `2 ^ 32`, and one significant digit of a power with a huge exponent. -/
def textFailures : Thunk Nat := ⟨fun _ =>
  countFailures
    [ DecimalText.parse "0e4294967296" == some 0
    , DecimalText.parse "-0e-99999999999" == some 0
    , DecimalText.parse "0.000e1000000000" == some 0
    , (Text.scan "0e4294967296").map (fun (stop, value) => (stop, value == 0)) == some (12, true)
    , (Text.scan "0x0p4294967296").map (fun (stop, value) => (stop, value == 0)) ==
        some (14, true)
    , (Constant.parse "0x0p4294967296k").map (fun literal => literal.value == 0) == some true
    , (Constant.parse "0e4294967296k").map (fun literal => literal.value == 0) == some true
    , DecimalText.significantDecimal floorMagnitude ⟨false, 1, 1000000000⟩ 1 ==
        ⟨false, 1, 1000000000⟩
    , DecimalText.significantDecimal floorMagnitude ⟨true, 0, 1000000000⟩ 3 == ⟨true, 0, -2⟩
    , HexText.significant floorMagnitude ⟨false, 1, 4000000000⟩ 1 ==
        ⟨false, 1, 4000000000⟩ ]⟩

open FloatLib.Floats.Formats.BinaryInterchange Model.Transcendentals.CorrectlyRounded in
/--
Binary128 functions near the top of the format by their public path: the function, the operand
and the correctly rounded result as encodings, from mpmath. The operands are `11356` and the
binary128 values nearest `3073 / 3`, `27001 / 3` and `9001 / 3`.
-/
def hintCases : List (Function × Nat × Nat) :=
  [ (.sinh, 0x400c62e0000000000000000000000000, 0x7ffd2f5c036bda9471f881247e0e3df7)
  , (.cosh, 0x400c62e0000000000000000000000000, 0x7ffd2f5c036bda9471f881247e0e3df7)
  , (.tanh, 0x40090015555555555555555555555555, 0x3fff0000000000000000000000000000)
  , (.exp2, 0x400c1942aaaaaaaaaaaaaaaaaaaaaaab, 0x6327428a2f98d728ae223ddab715c776)
  , (.exp10, 0x400a770aaaaaaaaaaaaaaaaaaaaaaaab, 0x66eddaf0038d30018fa509ec19d09394) ]

open FloatLib.Floats.Formats.BinaryInterchange Model.Transcendentals.CorrectlyRounded in
/-- Binary128 exponential and hyperbolic functions whose enclosure hint is evaluated on the grid. -/
def hintFailures : Thunk Nat := ⟨fun _ =>
  countWhereFailures hintCases fun (function, operand, expected) =>
    (Function.apply function (Model.ofNatBits (fmt := .binary128) operand)).value.toNatBits ==
      expected⟩

/-- The named groups run by `check numerics`, in order. -/
def checks : List (String × Thunk Nat) :=
  [ ("trigAccuracy", trigFailures)
  , ("softplus", softplusFailures)
  , ("hyperbolic", hyperbolicFailures)
  , ("tanhImaginary", tanhFailures)
  , ("textExponents", textFailures)
  , ("recommendedHint", hintFailures) ]

end FloatLibTests.Regression.Numerics
