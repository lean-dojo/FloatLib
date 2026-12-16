/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import Lean.Elab.Command
public import FloatLib.Floats.Formats.P3109.Arithmetic.External.Proof
public import FloatLib.Floats.Formats.P3109.Arithmetic.Instances -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.P3109.Arithmetic.Proof
public import FloatLib.Floats.Formats.P3109.Arithmetic.Queries.Proof
public import FloatLib.Floats.Formats.P3109.Arithmetic.Sqrt.Proof
public import FloatLib.Floats.Formats.P3109.Block.Proof
public import FloatLib.Floats.Formats.P3109.Block.Root.Proof
public import FloatLib.Floats.Formats.P3109.Conversion.Instances -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.P3109.Conversion.Proof
public import FloatLib.Floats.Formats.P3109.Conversion.Runtime
public import FloatLib.Floats.Formats.P3109.Projection.Direction
public import FloatLib.Tactic.FloatInfo

/-!
# Inspection reports for P3109 formats

`#float_info` on an `ExecFloat.P3109` type reads the closed descriptor and the installed
arithmetic and conversion capabilities, and describes the P3109 format. It keeps quiet about the
generic codebook carrier underneath, which stores the exact-width codes. This meta module is
optional.
-/

public meta section

namespace FloatLib.Floats.Formats.P3109.FloatInfo.Command

open Lean Elab Command Meta
open FloatLib.Floats.ExecFloat

/-- Recover the P3109 descriptor from its zero-cost codebook carrier. -/
private meta def extractFormat?
    (type : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (family, arguments) ←
      Inspection.execFamilyApplication?
        ``FloatLib.Floats.ExecFloat.Codebook.Family 3 type
    | return none
  let book := arguments[2]!
  let some codebookArguments ←
      unfoldUntilAppArgs?
        ``Format.codebook 1 book
    | return none
  return some (family, codebookArguments[0]!)

/--
What the report shows of a closed P3109 descriptor `Format`: its width and precision, the field
widths and exponent bias derived from the descriptor, and its signedness and domain as flags.
-/
private meta structure Summary where
  /-- Total number of encoded bits, `K`. -/
  bitWidth : Nat
  /-- Significand precision including the implicit leading bit, `P`. -/
  precision : Nat
  /-- Number of stored trailing significand bits, `P - 1`. -/
  trailingBits : Nat
  /-- Width of the biased exponent field. -/
  exponentBits : Nat
  /-- Exponent bias, `2 ^ (exponentBits - 1)`. -/
  exponentBias : Nat
  /-- Whether the format is signed, that is, has negative finite values. -/
  signed : Bool
  /-- Whether the datum set is extended, that is, contains the infinities. -/
  extended : Bool

/--
Read the `Summary` of the closed P3109 descriptor `format`, reducing each projection at full
transparency, one at a time in the order of the fields of `Summary`. The flag `signed` is true for
`Signedness.signed` and false for `Signedness.unsigned`, and `extended` is true for
`Domain.extended` and false for `Domain.finite`. The numbers must reduce to numerals and the flags
to one of these constructors; the first projection that does not fails with an error naming its
field.
-/
private meta def readSummary (format : Expr) : MetaM Summary := do
  let bitWidth ←
    Inspection.readNatProjection
      "P3109 descriptor"
      ``Format.bitWidth format
  let precision ←
    Inspection.readNatProjection
      "P3109 descriptor"
      ``Format.precision format
  let trailingBits ←
    Inspection.readNatProjection
      "P3109 descriptor"
      ``Format.trailingBits format
  let exponentBits ←
    Inspection.readNatProjection
      "P3109 descriptor"
      ``Format.exponentBits format
  let exponentBias ←
    Inspection.readNatProjection
      "P3109 descriptor"
      ``Format.exponentBias format
  let signed ←
    Inspection.readFlagProjection "P3109 descriptor"
      ``Format.signedness
      ``FloatLib.Floats.Formats.P3109.Signedness.signed
      ``FloatLib.Floats.Formats.P3109.Signedness.unsigned
      format
  let extended ←
    Inspection.readFlagProjection "P3109 descriptor"
      ``Format.domain
      ``FloatLib.Floats.Formats.P3109.Domain.extended
      ``FloatLib.Floats.Formats.P3109.Domain.finite
      format
  return { bitWidth, precision, trailingBits, exponentBits, exponentBias, signed, extended }

/--
The theorem groups about P3109 codes and the projection of exact values onto them: decoding and
checked encoding; the order of positive finite codes; the representation of dyadic and rational
projections; the rounding direction of dyadic projection; and the rounding formulas of rational
and external projection.
-/
private meta def projectionSurfaces : List TheoremSurface :=
  [ {
      topic := "exact representation and checked encoding"
      declarations :=
        [ ``FloatLib.Floats.ExecFloat.P3109.decode_eq_format_decode
        , ``Format.encodeDatumNat_decode
        , ``Format.encode?_decode
        , ``Format.sameDatum_decode_of_encode?_eq_some
        , ``Format.encode?_eq_some_iff
        , ``FloatLib.Floats.ExecFloat.P3109.decode_of_ofFiniteFields?_eq_some
        ]
      applicability := .verifiedForType
      scope := "every code and every successfully checked datum"
    }
  , {
      topic := "parameterized finite ordering"
      declarations :=
        [ ``Format.decodePositiveFinite_strictMono
      ]
      applicability := .verifiedForType
      scope :=
        "all positive finite code magnitudes, including P = 1 and the " ++
          "subnormal boundary"
    }
  , {
      topic := "dyadic and rational projection representation"
      declarations :=
        [ ``FloatLib.Floats.ExecFloat.P3109.decode_project
        , ``FloatLib.Floats.ExecFloat.P3109.decode_projectRat
        , ``Format.roundFiniteToPrecision_fitsPrecisionGrid
        , ``Format.roundFiniteRatToPrecision_fitsPrecisionGrid
        ]
      applicability := .verifiedForType
      scope :=
        "every valid descriptor, rounding mode, saturation mode, and exact input"
      numericalGuarantee? := some {
        kinds := [.range]
        statement :=
          "The rounded finite value lies on the descriptor's precision grid, and " ++
          "the encoded code decodes to the value produced by the executable " ++
          "round-then-saturate kernel. This is a representation theorem about that " ++
          "kernel; the rounding direction of each mode is a separate claim."
      }
    }
  , {
      topic := "deterministic rounding direction of dyadic projection"
      declarations :=
        [ ``Format.roundFiniteToPrecision_toRat_eq_int_mul
        , ``Format.roundFiniteToPrecision_towardZero
        , ``Format.roundFiniteToPrecision_towardZero_maximal
        , ``Format.roundFiniteToPrecision_up
        , ``Format.roundFiniteToPrecision_up_minimal
        , ``Format.roundFiniteToPrecision_down
        , ``Format.roundFiniteToPrecision_down_maximal
        , ``Format.roundFiniteToPrecision_nearestAway_abs_sub_le
        , ``Format.roundFiniteToPrecision_nearestAway_tie
        , ``Format.roundFiniteToPrecision_nearest_abs_sub_le
        , ``Format.roundFiniteToPrecision_nearest_tie
        , ``Format.roundFiniteToPrecision_toOdd_abs_sub_lt
        ]
      applicability := .verifiedForType
      scope :=
        "exact dyadic inputs under the six deterministic rounding modes, before " ++
        "saturation"
      numericalGuarantee? := some {
        kinds := [.rounding]
        statement :=
          "towardZero truncates to the nearest grid point of smaller magnitude; " ++
          "up and down select the adjacent grid point on the " ++
          "requested side; nearestAway and nearest stay within half " ++
          "a quantum and resolve exact ties toward larger magnitude, respectively " ++
          "toward the candidate with an even P3109 code; toOdd stays within one " ++
          "quantum and, when precision exceeds one, returns an odd significand " ++
          "when inexact."
      }
    }
  , {
      topic := "rational and external precision-rounding formulas"
      declarations :=
        [ ``Format.roundFiniteRatToPrecision_toRat
        , ``FloatLib.Floats.Formats.P3109.Arithmetic.External.roundFinite_toRat
        ]
      applicability := .verifiedForType
      scope :=
        "every rational input and all nine rounding modes, including each supplied " ++
        "stochastic word; external formats use their declared precision and bias"
      numericalGuarantee? := some {
        kinds := [.rounding]
        statement :=
          "The executable precision rounder equals the report's mathematical " ++
          "floor, fractional-part, and nearest-integer formulas. The proofs " ++
          "include precision-one code parity and exact ties. Direction and " ++
          "error bounds concern precision rounding before saturation."
      }
    }
  ]

/--
The theorem groups about the P3109 operations: exact arithmetic before one destination
projection; square roots against the exact real root; mixed, fused, and scaled arithmetic;
classification and adjacent finite values; ordinary conversion; and the projection and
reductions of scaled blocks.
-/
private meta def operationSurfaces : List TheoremSurface :=
  [ {
      topic := "exact arithmetic before one destination projection"
      declarations :=
        [ ``FloatLib.Floats.ExecFloat.P3109.decode_unary
        , ``FloatLib.Floats.ExecFloat.P3109.decode_binary
        , ``FloatLib.Floats.ExecFloat.P3109.decode_ternary
        , ``FloatLib.Floats.ExecFloat.P3109.decode_fma_finite
        , ``FloatLib.Floats.Formats.P3109.Arithmetic.fma_finite_real
        , ``FloatLib.Floats.Formats.P3109.Arithmetic.div_zero
        ]
      applicability := .verifiedForType
      scope :=
        "exact rational arithmetic, closed-domain special cases, and one supplied " ++
        "report projection; source and destination P3109 descriptors may differ"
    }
  , {
      topic := "square-root arithmetic against the exact real root"
      declarations :=
        [ ``FloatLib.Floats.Formats.P3109.Arithmetic.sqrtRoundAway_eq_real
        , ``FloatLib.Floats.Formats.P3109.Arithmetic.roundSqrtRatToPrecision_eq_real
        , ``FloatLib.Floats.Formats.P3109.Arithmetic.sqrtValue_eq_real
        , ``FloatLib.Floats.ExecFloat.P3109.decode_sqrt
        , ``FloatLib.Floats.ExecFloat.P3109.decode_rsqrt
        , ``FloatLib.Floats.ExecFloat.P3109.decode_hypot
        ]
      applicability := .verifiedForType
      scope :=
        "integer threshold comparisons refine the real square root under the " ++
        "supplied rounding and saturation policies, including exceptional inputs"
    }
  , {
      topic := "mixed, fused, and scaled arithmetic"
      declarations :=
        [ ``FloatLib.Floats.Formats.P3109.Arithmetic.Mixed.faa_eq_project_finite
        , ``FloatLib.Floats.Formats.P3109.Arithmetic.Mixed.scaledAdd_eq_project_finite
        , ``FloatLib.Floats.Formats.P3109.Arithmetic.Mixed.scaledMul_eq_project_finite
        , ``FloatLib.Floats.Formats.P3109.Arithmetic.External.project_refines
        , ``FloatLib.Floats.Formats.P3109.Arithmetic.External.mixed_ternary_refines
        ]
      applicability := .verifiedForType
      scope :=
        "exact intermediates with one supplied destination projection; external " ++
        "encoding preserves the projected value without a second rounding"
    }
  , {
      topic := "classification and adjacent finite values"
      declarations :=
        [ ``Format.no_decodePositiveFinite_between
        , ``Format.no_subnormal_of_precision_eq_one
        , ``FloatLib.Floats.ExecFloat.P3109.isNormal_or_isSubnormal
        , ``FloatLib.Floats.ExecFloat.P3109.nextGreaterThan_of_isNaN
        , ``FloatLib.Floats.ExecFloat.P3109.nextLessThan_of_isNaN
        ]
      applicability := .verifiedForType
      scope :=
        "descriptor-specific finite classes, adjacent positive codes, and NaN " ++
        "propagation in neighbor operations"
    }
  , {
      topic := "ordinary conversion capability"
      declarations :=
        [ ``FloatLib.Floats.ExecFloat.P3109.Conversion.implements_run
        , ``FloatLib.Floats.ExecFloat.P3109.Conversion.sameDatum_decode_run_value
        ]
      applicability := .verifiedForType
      scope :=
        "all exact-rational finite, infinity, and exceptional observations"
    }
  , {
      topic := "scaled block projection and reductions"
      declarations :=
        [ ``FloatLib.Floats.Formats.P3109.Block.decode_project_lane
        , ``FloatLib.Floats.Formats.P3109.Block.decode_convertFrom_lane
        , ``FloatLib.Floats.Formats.P3109.Block.normalize_finite
        , ``FloatLib.Floats.Formats.P3109.Block.normalize_zero
        , ``FloatLib.Floats.Formats.P3109.Block.sumExact_finite
        , ``FloatLib.Floats.Formats.P3109.Block.productExact_finite
        , ``FloatLib.Floats.Formats.P3109.Block.dotExact_finite
        , ``FloatLib.Floats.Formats.P3109.Block.decode_dotProduct
        , ``FloatLib.Floats.Formats.P3109.BlockRoot.normalize_finite_real
        , ``FloatLib.Floats.Formats.P3109.BlockRoot.rounded_eq_real
        , ``FloatLib.Floats.Formats.P3109.BlockRoot.decode_project
        ]
      applicability := .verifiedForType
      scope :=
        "nonempty independently scaled blocks with exact source decoders; " ++
        "one destination projection after complete exact evaluation"
    }
  ]

/--
The report on the P3109 format whose descriptor reads as `summary`. Its representation and value
entries are computed from `summary`; its family, standard, rounding, execution,
specialized-operation, theorem, and nonclaim entries are the same for every P3109 format. It
leaves the conversions and related theorems empty; `Inspection.renderExecProfile` attaches the
conversions.
-/
private meta def profile (summary : Summary) : FormatProfile :=
  {
    family := "P3109 binary floating-point format"
    standard :=
      "IEEE P3109 Interim Report v4.1, 14 September 2026 (unapproved draft)"
    representation :=
      [ ⟨"storage", s!"BitVec {summary.bitWidth}"⟩
      , ⟨"total bits (K)", toString summary.bitWidth⟩
      , ⟨"precision (P)", toString summary.precision⟩
      , ⟨"signed", yesNo summary.signed⟩
      , ⟨"datum set", if summary.extended then "extended" else "finite"⟩
      , ⟨"exponent bits", toString summary.exponentBits⟩
      , ⟨"stored trailing bits", toString summary.trailingBits⟩
      , ⟨"exponent bias", toString summary.exponentBias⟩
      ]
    values :=
      [ ⟨"finite values", "yes; normal values, zero, and subnormals when P > 1"⟩
      , ⟨"negative finite values", yesNo summary.signed⟩
      , ⟨"zero", "one unsigned zero code"⟩
      , ⟨"positive infinity", yesNo summary.extended⟩
      , ⟨"negative infinity", yesNo (summary.signed && summary.extended)⟩
      , ⟨"NaN", "one descriptor-dependent code"⟩
      ]
    rounding :=
      [ ⟨"projection order", "round to precision, then saturate, then encode"⟩
      , ⟨"deterministic modes",
          "toward zero, ±infinity, nearest-away, nearest-even, and to-odd"⟩
      , ⟨"stochastic modes", "P3109 stochastic A, B, and C with explicit random bits"⟩
      , ⟨"saturation modes", "finite, propagate, and none"⟩
      , ⟨"default conversion", "nearest-even with no saturation request"⟩
      ]
    execution :=
      [ ⟨"projection",
          "direct exact-integer/rational round, saturate, encode path; no host float"⟩
      , ⟨"width policy",
          "one parameterized implementation; no named-width dispatch branches"⟩
      , ⟨"backend proof",
          "decoding the executable result matches the exact projected datum"⟩
      ]
    specializedOperations :=
      [ ⟨"project / ofDyadic",
          "explicit projection from exact dyadic values under a named policy"⟩
      , ⟨"projectRat / ofRat",
          "single-rounding projection from exact rational values"⟩
      , ⟨"encode?",
          "checked encoding of an already representable datum; performs no rounding"⟩
      , ⟨"ofFiniteFields?",
          "checked construction from named P3109 representation fields"⟩
      , ⟨"mixed and scaled operations",
          "independent source and destination formats, FMA, fused addition, and exact \
            scaling"⟩
      , ⟨"external destinations",
          "binary16, binary32, and BFloat16 with exact encoding after report projection"⟩
      , ⟨"extrema and queries",
          "numeric and magnitude extrema, classification, format limits, and neighbors"⟩
      , ⟨"scaled blocks",
          "conversion, maximum-finite scale selection, exact reductions and mixed dots"⟩
      , ⟨"block elementwise arithmetic",
          "exact closed expressions and roots with lane-specific random words"⟩
      ]
    theoremSurfaces := projectionSurfaces ++ operationSurfaces
    nonclaims :=
      [ "the P3109 interim report is an approved IEEE standard"
      , "the operation proofs establish complete report-wide formal certification"
      , "the direct software projection is equivalent to a particular hardware instruction"
      , "P3109's single NaN retains IEEE NaN payload or signaling metadata"
      ]
  }

elab_rules : command
  | `(#float_info%$tk $type:term) =>
      FloatLib.Floats.ExecFloat.FloatInfo.Command.withElaboratedType
          type fun typeExpr => do
        let some (family, format) ← extractFormat? typeExpr
          | throwUnsupportedSyntax
        let summary ← readSummary format
        logInfoAt tk <| ← Inspection.renderExecProfile (profile summary) typeExpr family

end FloatLib.Floats.Formats.P3109.FloatInfo.Command
