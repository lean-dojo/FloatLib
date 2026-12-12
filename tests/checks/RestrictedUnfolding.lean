module

import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Finite
import FloatLib.Floats.Interval.Quantized
import FloatLib.Numerics.Enclosure.Rational.Runtime

open FloatLib.Numerics FloatLib.Floats.Interval FloatLib.Floats.Formats.BinaryInterchange.Model

example (left right : FloatLib.Numerics.Dyadic) (replacement : Nat)
    (equation : left.significand * right.significand = replacement) :
    (mulDyadic left right).significand = replacement := by
  simp only [mulDyadic]
  rw [equation]

example (rounder : Rounder) (interval : RInterval) (replacement : ℝ)
    (equation : Real.exp interval.lo = replacement) :
    (RInterval.exp rounder interval).lo = rounder.down replacement := by
  simp only [RInterval.exp]
  rw [equation]

example (rounder : Rounder) (interval : RInterval) (replacement : ℝ)
    (equation : Real.tanh interval.lo = replacement) :
    (RInterval.tanh rounder interval).lo = rounder.down replacement := by
  simp only [RInterval.tanh]
  rw [equation]

example (rounder : Rounder) (interval : RInterval) (replacement : ℝ)
    (equation : Real.sqrt interval.lo = replacement) :
    (RInterval.sqrt rounder interval).lo = rounder.down replacement := by
  simp only [RInterval.sqrt]
  rw [equation]

example (rounder : Rounder) (interval : RInterval) (replacement : ℝ)
    (equation : Real.log interval.lo = replacement) :
    (RInterval.log rounder interval).lo = rounder.down replacement := by
  simp only [RInterval.log]
  rw [equation]

example (interval : RationalInterval) (negative : interval.hi < 0) :
    0 < (RationalInterval.neg interval).lo := neg_pos.mpr negative
