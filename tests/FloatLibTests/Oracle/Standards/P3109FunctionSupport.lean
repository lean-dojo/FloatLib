module

public import FloatLib.Floats.Formats.P3109.Functions.Runtime
public import FloatLib.Floats.Formats.P3109.Functions.Recommended.Runtime

/-! Shared corpus policies and exact-expression observations for scalar and block functions. -/

open FloatLib.Numerics FloatLib.Floats
open Formats.P3109

namespace P3109FunctionSupport

/-- Deterministic policies and all stochastic words at widths zero through two. -/
public def modes : Array RoundingMode := Id.run do
  let mut result := #[.towardZero, .up, .down, .nearestAway, .nearest, .toOdd]
  for width in [:3] do
    for word in [:2 ^ width] do
      let random := RandomBits.ofNat width word
      result := result ++ #[.stochasticA random, .stochasticB random, .stochasticC random]
  return result

/-- The chapter 4 unary operations in the order used by the corpus. -/
public def operations : Array Functions.Unary :=
  #[.log, .log2, .logOnePlus, .exp, .exp2, .expMinusOne,
    .sin, .cos, .tan, .arcSin, .arcCos, .arcTan,
    .sinh, .cosh, .tanh, .arcSinh, .arcCosh, .arcTanh,
    .sinPi, .cosPi, .tanPi, .arcSinPi, .arcCosPi, .arcTanPi, .softplus]

/-- Report spellings in the same order as `operations`. -/
public def names : Array String :=
  #["Log", "Log2", "LogOnePlus", "Exp", "Exp2", "ExpMinusOne",
    "Sin", "Cos", "Tan", "ArcSin", "ArcCos", "ArcTan",
    "Sinh", "Cosh", "Tanh", "ArcSinh", "ArcCosh", "ArcTanh",
    "SinPi", "CosPi", "TanPi", "ArcSinPi", "ArcCosPi", "ArcTanPi", "Softplus"]

/-- The policies of a row in column order: each mode with finite, propagating and no
saturation. -/
public def policies : Array (RoundingMode × SaturationMode) :=
  modes.flatMap fun mode => #[(mode, .finite), (mode, .propagate), (mode, .none)]

/-- The policy column in which the public operation of the `index`-th call is compared. Successive
calls go through all of them. -/
public def column (index : Nat) : Nat :=
  index % policies.size

/-- The policy of a column. -/
public def policy (column : Nat) : RoundingMode × SaturationMode :=
  policies.getD column (.nearest, .none)

/-- The format parameters written in each comparison row. -/
public def descriptor (format : Format) : String :=
  s!"{format.bitWidth},{format.precision},{format.signedness == .signed},\
      {format.domain == .extended}"

/-- Emit the projection of an exact expression under every policy, from one prepared comparator,
and stop where it differs from `publicCode`, the code that the public operation returned under the
policy of `column`. -/
public def observe (stdout : IO.FS.Stream) (format : Format) (heading : String)
    (expression : NumericalValue FunctionExpr) (column publicCode : Nat) : IO Unit := do
  let prepared := expression.map (fun expr => expr.prepare 8)
  let mut row := heading
  for index in [:policies.size] do
    let (mode, saturation) := policy index
    let datum := format.saturate saturation mode (prepared.map (fun compare =>
      ComparisonRounding.rounded format mode compare.compare))
    let code := (BitVec.ofNat format.bitWidth
      (Format.Internal.encodeDatumNat format datum)).toNat
    if index == column && code != publicCode then
      throw (IO.userError
        s!"public/cached mismatch: {heading}, column {column}, {publicCode}, {code}")
    row := row ++ s!",{code}"
  stdout.putStrLn row


end P3109FunctionSupport
