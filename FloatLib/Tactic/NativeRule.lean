/-
Copyright (c) 2026 FloatLib. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: FloatLib Team
-/

module

public meta import FloatLib.Tactic.Roundoff.Extension -- shake: keep (public reexport)
public import FloatLib.Floats.Formats.BinaryInterchange.Configured.Real -- shake: keep (public reexport)

/-!
# The `native_rule` command

A native carrier, such as Lean's `Float32`, is read by `roundoff` through its import into a
configured format, such as `ExecFloat.Binary.ofFloat32` into binary32. For each operation of the
carrier the library proves that the import of the native result is the configured operation on
the imports, for every input or for inputs with finite imports. `native_rule` states that
agreement as the two rules that `roundoff` reads: the real value of the import, and its
finiteness.
-/

public meta section

namespace FloatLib.Floats.ExecFloat.Binary

/--
`native_rule name : conversion carrier into target, native ↦ op (x y) := agreement` declares, for
the operation `native` of the native carrier `carrier` that `conversion` imports into the
configured type `target`, and the configured operation `op` on the operands `x y`, the two rules

* `toReal_name : toReal (conversion (native x y)) = toReal (op (conversion x) (conversion y))` and
* `isFinite_name`, which concludes `isFinite (conversion (native x y)) = true` from the
  finiteness of `op (conversion x) (conversion y)`,

and registers both with `roundoff`. `agreement x y` proves
`conversion (native x y) = op (conversion x) (conversion y)` for every input. The operands may be
one, two or more.

With `by finiteness` at the end, the agreement holds for finite operands:
`agreement x y hx hy` asks for the native finiteness tests of `x` and `y`, `finiteness x` equates
the finiteness of `conversion x` with that test, and both rules get the premises
`isFinite (conversion x) = true` and `isFinite (conversion y) = true`.

`native_rule name : conversion carrier into target, op := agreement by finiteness` is the case of
a binary operation with one name on both carriers, such as `HAdd.hAdd`.
-/
syntax (name := nativeRule) "native_rule " ident " : " ident ident &" into " ident ", "
    ident " ↦ " ident " (" ident* ")" " := " ident (" by " ident)? : command

/--
`native_rule name : conversion carrier into target, op := agreement by finiteness` declares the
two rules of a binary operation `op` that has one name on the native carrier and on the
configured type, such as `HAdd.hAdd`, for operands with finite imports: it is
`native_rule name : conversion carrier into target, op ↦ op (x y) := agreement by finiteness`.
-/
macro "native_rule " name:ident " : " conversion:ident carrier:ident &" into " target:ident ", "
    op:ident " := " agreement:ident " by " finiteness:ident : command =>
  `(native_rule $name : $conversion $carrier into $target, $op ↦ $op (x y) :=
    $agreement by $finiteness)

macro_rules
  | `(native_rule $name : $conversion $carrier into $target, $native ↦ $op ($args*) :=
      $agreement) => do
    let value := Lean.mkIdent (Lean.Name.mkSimple s!"toReal_{name.getId}")
    let finite := Lean.mkIdent (Lean.Name.mkSimple s!"isFinite_{name.getId}")
    let imports ← args.mapM fun arg => `(($conversion $arg : $target))
    `(/-- The import of this native operation has the real value of the configured operation on
      the imports, for every input. -/
      @[roundoff_rule] theorem $value ($args* : $carrier) :
          toReal ($conversion ($native $args*) : $target) = toReal ($op $imports*) :=
        congrArg toReal ($agreement $args*)
      /-- The import of this native operation is finite when the configured operation on the
      imports is. -/
      @[roundoff_rule] theorem $finite {$args* : $carrier}
          (hresult : isFinite ($op $imports*) = true) :
          isFinite ($conversion ($native $args*) : $target) = true :=
        (congrArg isFinite ($agreement $args*)).trans hresult)
  | `(native_rule $name : $conversion $carrier into $target, $native ↦ $op ($args*) :=
      $agreement by $finiteness) => do
    let value := Lean.mkIdent (Lean.Name.mkSimple s!"toReal_{name.getId}")
    let finite := Lean.mkIdent (Lean.Name.mkSimple s!"isFinite_{name.getId}")
    let imports ← args.mapM fun arg => `(($conversion $arg : $target))
    let premises := args.map fun arg => Lean.mkIdent (Lean.Name.mkSimple s!"h{arg.getId}")
    let binders ← (args.zip premises).mapM fun (arg, premise) =>
      `(bracketedBinder| ($premise : isFinite ($conversion $arg : $target) = true))
    let facts ← (args.zip premises).mapM fun (arg, premise) =>
      `((($finiteness $arg).symm.trans $premise))
    `(/-- The import of this native operation on values with finite imports has the real value
      of the configured operation on the imports. -/
      @[roundoff_rule] theorem $value {$args* : $carrier} $binders* :
          toReal ($conversion ($native $args*) : $target) = toReal ($op $imports*) :=
        congrArg toReal ($agreement $args* $facts*)
      /-- The import of this native operation on values with finite imports is finite when the
      configured operation on the imports is. -/
      @[roundoff_rule] theorem $finite {$args* : $carrier} $binders*
          (hresult : isFinite ($op $imports*) = true) :
          isFinite ($conversion ($native $args*) : $target) = true :=
        (congrArg isFinite ($agreement $args* $facts*)).trans hresult)

end FloatLib.Floats.ExecFloat.Binary
