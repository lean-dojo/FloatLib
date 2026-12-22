module

import FloatLibTests.Oracle.Standards.P3109FunctionSupport
import FloatLib.Floats.Formats.P3109.Arithmetic.ScaledFunctions

/-!
P3109 chapter 5 function observations. Three-lane blocks exhaust every element
word of each selected small descriptor. Scale and right-operand formats differ
from the element format. Exact function expressions are reused across policies, and
each block or scaled call runs under one of them, the next one in column order, and
must return the code of that column.

P3109 interim report v4.1, §§5.6–5.8, specifies these operation families.
-/

open FloatLib.Numerics FloatLib.Floats
open Formats.P3109 P3109FunctionSupport

abbrev Scale := ExecFloat.P3109 Format.binary8p3se

def scales : Array Scale :=
  #[ExecFloat.P3109.zero, ExecFloat.P3109.ofRat 1, ExecFloat.P3109.ofRat (-2),
    ExecFloat.P3109.positiveInfinity, ExecFloat.P3109.negativeInfinity, ExecFloat.P3109.nan]

def resultScales : Array Scale := scales.push (ExecFloat.P3109.ofRat (1 / 2))

def publicBlockFunctions {source : Format} :
    Array ((target : Format) → BlockPolicy 3 → Block Scale (ExecFloat.P3109 source) 3 →
      Scale → Block Scale (ExecFloat.P3109 target) 3) :=
  #[fun f p x s => Block.BlockLog f p x s,
    fun f p x s => Block.BlockLog2 f p x s,
    fun f p x s => Block.BlockLogOnePlus f p x s,
    fun f p x s => Block.BlockExp f p x s,
    fun f p x s => Block.BlockExp2 f p x s,
    fun f p x s => Block.BlockExpMinusOne f p x s,
    fun f p x s => Block.BlockSin f p x s,
    fun f p x s => Block.BlockCos f p x s,
    fun f p x s => Block.BlockTan f p x s,
    fun f p x s => Block.BlockArcSin f p x s,
    fun f p x s => Block.BlockArcCos f p x s,
    fun f p x s => Block.BlockArcTan f p x s,
    fun f p x s => Block.BlockSinh f p x s,
    fun f p x s => Block.BlockCosh f p x s,
    fun f p x s => Block.BlockTanh f p x s,
    fun f p x s => Block.BlockArcSinh f p x s,
    fun f p x s => Block.BlockArcCosh f p x s,
    fun f p x s => Block.BlockArcTanh f p x s,
    fun f p x s => Block.BlockSinPi f p x s,
    fun f p x s => Block.BlockCosPi f p x s,
    fun f p x s => Block.BlockTanPi f p x s,
    fun f p x s => Block.BlockArcSinPi f p x s,
    fun f p x s => Block.BlockArcCosPi f p x s,
    fun f p x s => Block.BlockArcTanPi f p x s,
    fun f p x s => Block.BlockSoftplus f p x s]

def publicScaledFunctions {source : Format} :
    Array ((target : Format) → Scale → ExecFloat.P3109 source → RoundingMode → SaturationMode →
      ExecFloat.P3109 target) :=
  #[fun f s x m t => Arithmetic.Mixed.ScaledLog f s x m t,
    fun f s x m t => Arithmetic.Mixed.ScaledLog2 f s x m t,
    fun f s x m t => Arithmetic.Mixed.ScaledLogOnePlus f s x m t,
    fun f s x m t => Arithmetic.Mixed.ScaledExp f s x m t,
    fun f s x m t => Arithmetic.Mixed.ScaledExp2 f s x m t,
    fun f s x m t => Arithmetic.Mixed.ScaledExpMinusOne f s x m t,
    fun f s x m t => Arithmetic.Mixed.ScaledSin f s x m t,
    fun f s x m t => Arithmetic.Mixed.ScaledCos f s x m t,
    fun f s x m t => Arithmetic.Mixed.ScaledTan f s x m t,
    fun f s x m t => Arithmetic.Mixed.ScaledArcSin f s x m t,
    fun f s x m t => Arithmetic.Mixed.ScaledArcCos f s x m t,
    fun f s x m t => Arithmetic.Mixed.ScaledArcTan f s x m t,
    fun f s x m t => Arithmetic.Mixed.ScaledSinh f s x m t,
    fun f s x m t => Arithmetic.Mixed.ScaledCosh f s x m t,
    fun f s x m t => Arithmetic.Mixed.ScaledTanh f s x m t,
    fun f s x m t => Arithmetic.Mixed.ScaledArcSinh f s x m t,
    fun f s x m t => Arithmetic.Mixed.ScaledArcCosh f s x m t,
    fun f s x m t => Arithmetic.Mixed.ScaledArcTanh f s x m t,
    fun f s x m t => Arithmetic.Mixed.ScaledSinPi f s x m t,
    fun f s x m t => Arithmetic.Mixed.ScaledCosPi f s x m t,
    fun f s x m t => Arithmetic.Mixed.ScaledTanPi f s x m t,
    fun f s x m t => Arithmetic.Mixed.ScaledArcSinPi f s x m t,
    fun f s x m t => Arithmetic.Mixed.ScaledArcCosPi f s x m t,
    fun f s x m t => Arithmetic.Mixed.ScaledArcTanPi f s x m t,
    fun f s x m t => Arithmetic.Mixed.ScaledSoftplus f s x m t]

def sourceFormat (profile : Nat) : Format :=
  match profile with
  | 0 => Format.signed 3 2 .finite
  | 1 => Format.signed 3 2 .extended
  | 2 => Format.unsigned 3 2 .extended
  | 3 => Format.signed 3 1 .extended
  | _ => Format.unsigned 3 3 .finite

/-- Emit the documented comparison corpus. Each block or scaled call runs under the policy of the
next column, so successive calls go through every policy. -/
public def main (arguments : List String) : IO Unit := do
  let source := sourceFormat (arguments[0]?.bind String.toNat? |>.getD 0)
  let stdout ← IO.getStdout
  let mut calls := 0
  for target in [source, Format.binary8p3se] do
    stdout.putStrLn s!"F,{descriptor source},{descriptor target}"
    for scale in scales do
      for word in [:source.modulus] do
        let values : Vector (ExecFloat.P3109 source) 3 := Vector.ofFn fun lane =>
          ExecFloat.P3109.ofNatBits (word + lane.val)
        let block : Block Scale (ExecFloat.P3109 source) 3 := ⟨scale, values⟩
        let exact := Block.decode block
        for (operation, (name, (blockCall, scaledCall))) in
            operations.zip (names.zip ((publicBlockFunctions (source := source)).zip
              (publicScaledFunctions (source := source)))) do
          let expressions := exact.map (Functions.unary operation)
          for resultScale in resultScales do
            let (mode, saturation) := policy (column calls)
            let output := blockCall target ⟨.scalar mode, saturation⟩ block resultScale
            for lane in [:3] do
              if h : lane < 3 then
                let expression := FunctionBlock.normalize (Arithmetic.Mixed.decode resultScale)
                  expressions[lane]
                observe stdout target
                  s!"U,{name},{scale.toNatBits},{resultScale.toNatBits},{values[lane].toNatBits}"
                  expression (column calls) output.values[lane].toNatBits
            calls := calls + 1
          for lane in [:3] do
            if h : lane < 3 then
              let (mode, saturation) := policy (column calls)
              let output := scaledCall target scale values[lane] mode saturation
              observe stdout target s!"S,{name},{scale.toNatBits},0,{values[lane].toNatBits}"
                (FunctionBlock.normalize (.finite 1) expressions[lane]) (column calls)
                output.toNatBits
              calls := calls + 1
        for xWord in [0, 1, 64, 127, 128, 192, 255] do
          let rightValues : Vector Scale 3 := Vector.ofFn fun lane =>
            ExecFloat.P3109.ofNatBits (xWord + lane.val)
          let right : Block Rat Scale 3 := ⟨-2, rightValues⟩
          let rightExact := Block.decode right
          for piScaled in [false, true] do
            let name := if piScaled then "ArcTan2Pi" else "ArcTan2"
            let expressions := Vector.ofFn fun lane : Fin 3 =>
              Functions.arcTan2 piScaled exact[lane.val] rightExact[lane.val]
            for resultScale in resultScales do
              let (mode, saturation) := policy (column calls)
              let blockPolicy : BlockPolicy 3 := ⟨.scalar mode, saturation⟩
              let output := if piScaled then
                  Block.BlockArcTan2Pi target blockPolicy block right resultScale
                else Block.BlockArcTan2 target blockPolicy block right resultScale
              for lane in [:3] do
                if h : lane < 3 then
                  let expression := FunctionBlock.normalize (Arithmetic.Mixed.decode resultScale)
                    expressions[lane]
                  observe stdout target
                    s!"B,{name},{scale.toNatBits},{resultScale.toNatBits},{values[lane].toNatBits},\
                        {rightValues[lane].toNatBits}"
                    expression (column calls) output.values[lane].toNatBits
              calls := calls + 1
            for lane in [:3] do
              if h : lane < 3 then
                let (mode, saturation) := policy (column calls)
                let output := if piScaled then Arithmetic.Mixed.ScaledArcTan2Pi target
                    scale values[lane] (-2 : Rat) rightValues[lane] mode saturation
                  else Arithmetic.Mixed.ScaledArcTan2 target
                    scale values[lane] (-2 : Rat) rightValues[lane] mode saturation
                observe stdout target
                  s!"T,{name},{scale.toNatBits},0,{values[lane].toNatBits},\
                      {rightValues[lane].toNatBits}"
                  (FunctionBlock.normalize (.finite 1) expressions[lane]) (column calls)
                  output.toNatBits
                calls := calls + 1
