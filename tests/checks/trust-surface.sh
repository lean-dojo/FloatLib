#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$root"

# shellcheck source=tests/lib/sources.sh
source "$root/tests/lib/sources.sh"

# shellcheck source=tests/lib/lake.sh
source "$root/tests/lib/lake.sh"

source_only=0
case "${1:-}" in
  "") ;;
  --source-only) source_only=1 ;;
  *)
    printf 'usage: %s [--source-only]\n' "$0" >&2
    exit 2
    ;;
esac

# Reuse source discovery for all Lean entry points, including benchmark and site tools. A
# lakefile can set an option for every module, so the lakefiles are read too, Lean and TOML ones.
mapfile -t trust_sources < <(
  floatlib_lean_files FloatLib.lean FloatLib tests benchmarks site
  git ls-files --cached --others --exclude-standard -- 'lakefile.lean' '*/lakefile.lean' \
    'lakefile.toml' '*/lakefile.toml' ':(exclude)**/.lake/**'
)

# The opt-in host-FPU operations carry no refinement certificate. Every import of their module
# is counted below, and the module stays outside the axiom audit.
export FLOATLIB_UNCHECKED_MODULE=FloatLib.Floats.Formats.BinaryInterchange.Configured.NativeFPU.Unchecked

python3 - "${trust_sources[@]}" <<'PYTHON'
from bisect import bisect_right
from collections import Counter, defaultdict
from pathlib import Path
import os
import re
import sys

# Native evaluation admits compiler results through axioms. Keep exact per-file counts so that
# adding another use to an approved file still fails. These five entries total 47 sites.
allowed_native = {
    "tests/FloatLibTests/Conformance/Formats/Configured.lean": 2,
    "tests/FloatLibTests/Conformance/Formats/Conversion.lean": 10,
    "tests/FloatLibTests/Conformance/Formats/LowBit.lean": 3,
    "tests/FloatLibTests/Conformance/P3109/Projection.lean": 18,
    "tests/FloatLibTests/Conformance/Posit/ExecutionBoundaries.lean": 14,
}
# Replacements are invisible to collectAxioms. The sole approved implementation replaces
# toDyadic?; its equality theorem follows it in the same file and is registered with
# `@[replacement_proof]`. The six test sites are the inputs of the registration check
# (`Provenance.requireCompiled`): a wrong replacement that `@[compiler_optimize]` must refuse,
# a correct one that it accepts with its registered proof, a correct one that an `attribute`
# command then retargets, which it must refuse (two sites), and two constructor indices written
# by hand that it must refuse, where Lean's generated one is accepted.
allowed_replacements = {
    "FloatLib/Floats/Formats/Posit/Model/Decode.lean": 1,
    "tests/FloatLibTests/Tactic/KernelOptimize.lean": 6,
}
# The inspection command evaluates a closed String in MetaM. The roundoff registry evaluates a
# registered `Extension` declaration, as Lean's attribute registries do. `#roundoff_check` runs a
# program at closed inputs to report its value beside a bound (one evaluation, whose safety
# argument is the second occurrence of the word). The site exporter loads a Lean environment with
# initializers enabled. The test site is a read of the constructor tag written by hand, the
# input that the registration check must refuse under a definition that is not the constructor
# index. `decide_refines` evaluates closed formats and profiles to choose which proof to build,
# which the kernel then checks. None is a numerical implementation or a proof.
allowed_unsafe = {
    "FloatLib/Tactic/FloatInfo/Inspection.lean": 1,
    "FloatLib/Tactic/Refines.lean": 1,
    "FloatLib/Tactic/Roundoff/Check.lean": 2,
    "FloatLib/Tactic/Roundoff/Extension.lean": 1,
    "site/tooling/ExportNodes.lean": 1,
    "tests/FloatLibTests/Tactic/KernelOptimize.lean": 1,
}
# The explicit host boundary is used by native conformance, code generation, and site export.
allowed_imports = {
    "benchmarks/lean/FloatLibBenchmarks/Codegen/ConfiguredBinary.lean": 1,
    "tests/FloatLibTests/Conformance/BinaryInterchange/NativeExecution.lean": 1,
    "site/tooling/ExportNodes.lean": 1,
}
unchecked_module = os.environ["FLOATLIB_UNCHECKED_MODULE"]
# The separate native 16-bit carriers trust host IEEE binary32 and Figueroa's double-rounding
# argument. Arithmetic remains unchecked; narrowing, widening and normalization are proved.
# The test imports the module twice: publicly, and as `meta` for the `#eval` checks of the
# carriers' `Repr` instances, which run at elaboration time.
allowed_carrier_imports = {
    "FloatLib/Floats/Formats/IEEE754.lean": 1,
    "tests/FloatLibTests/Regression/BinaryInterchange/NativeHalf.lean": 2,
}
carrier_module = "FloatLib.Floats.Formats.IEEE754.Native.Half"
raw_pattern = re.compile(r'r(#*)"')
char_pattern = re.compile(r"'(?:\\(?:u[0-9a-fA-F]{4}|x[0-9a-fA-F]{2}|.)|[^'\\\n])'")
word_pattern = re.compile(r"[\w'!?]+")


def mask_lean(source, keep_strings=False):
    """Blank comments/literal text without moving offsets or newlines; retain interpolation holes.
    With `keep_strings`, string text stays as code: a lakefile passes options in strings.

    The source alone does not say whether Lean interpolates a string, since a macro such as
    `throwError` decides it, and the two readings of a string with a brace can end at different
    quotes. So both are followed from every such string, and the text that is code in some reading
    that reaches the end of the file is retained."""
    done = (None, len(source), ())

    def plain_end(start):
        """The offset after the string literal at `start` read as plain text, and whether the
        literal holds a brace."""
        pos, brace = start + 1, False
        while pos < len(source):
            if source[pos] == '"':
                return pos + 1, brace
            brace |= source[pos] == "{"
            pos += 2 if source[pos] == "\\" else 1
        return None, brace

    def text(start, holes):
        """Read the text of an interpolated string up to its next hole or its end."""
        pos = start
        while pos < len(source):
            kept = [(start, pos + 1)] if keep_strings else [(pos, pos + 1)]
            if source[pos] == '"':
                return [(kept if keep_strings else [], ("code", pos + 1, holes))]
            if source[pos] == "{":
                return [(kept, ("code", pos + 1, holes + (1,)))]
            pos += 2 if source[pos] == "\\" else 1
        return []

    def code(pos, holes):
        """Read code up to the next string with a brace, the end of the innermost hole or the end
        of the file. `holes` has the open braces of each enclosing interpolation hole."""
        kept, begin = [], pos
        braces = holes[-1] if holes else 0
        while pos < len(source):
            start = pos
            if source.startswith("--", pos):
                end = source.find("\n", pos)
                pos = len(source) if end < 0 else end
            elif source.startswith("/-", pos):
                depth = 1
                pos += 2
                while pos < len(source) and depth:
                    if source.startswith("/-", pos):
                        depth += 1
                        pos += 2
                    elif source.startswith("-/", pos):
                        depth -= 1
                        pos += 2
                    else:
                        pos += 1
                if depth:
                    return []
            elif source[pos] == "r" and (raw := raw_pattern.match(source, pos)):
                # Raw literals close with the opening number of hashes; escapes do not apply.
                closer = '"' + raw[1]
                end = source.find(closer, raw.end())
                if end < 0:
                    return []
                pos = end + len(closer)
                if keep_strings:
                    continue
            elif source[pos] == '"':
                end, brace = plain_end(pos)
                if brace:
                    kept.append((begin, pos))
                    inside = holes[:-1] + (braces,) if holes else ()
                    readings = [(kept, ("text", pos + 1, inside))]
                    if end is not None:
                        shown = kept + [(pos, end)] if keep_strings else kept
                        readings.append((shown, ("code", end, inside)))
                    return readings
                if end is None:
                    return []
                pos = end
                if keep_strings:
                    continue
            elif source[pos] == "'" and (char := char_pattern.match(source, pos)):
                pos = char.end()
            elif source[pos] == "«":
                end = source.find("»", pos + 1)
                if end < 0:
                    return []
                pos = end + 1
                continue
            elif word := word_pattern.match(source, pos):
                # Skip whole identifiers, including primes, so an internal r or apostrophe
                # cannot be mistaken for the start of a literal.
                pos = word.end()
                continue
            else:
                pos += 1
                if holes and source[start] == "{":
                    braces += 1
                elif holes and source[start] == "}":
                    braces -= 1
                    if not braces:
                        return [(kept + [(begin, pos)], ("text", pos, holes[:-1]))]
                continue
            # A comment or a literal was read: it is blank.
            kept.append((begin, start))
            begin = pos
        return [] if holes else [(kept + [(begin, pos)], done)]

    # Follow every reading, then keep the steps from which the end of the file is reached.
    first = ("code", 0, ())
    sources, pending = {first: []}, [first]
    while pending:
        state = pending.pop()
        kind, pos, holes = state
        for kept, following in (code if kind == "code" else text)(pos, holes):
            if following not in sources:
                sources[following] = []
                if following != done:
                    pending.append(following)
            sources[following].append((state, kept))
    if done not in sources:
        raise ValueError("no reading of the string literals and comments reaches the end")
    masked = [char if char == "\n" else " " for char in source]
    complete, pending = {done}, [done]
    while pending:
        for state, kept in sources[pending.pop()]:
            for start, end in kept:
                masked[start:end] = source[start:end]
            if state not in complete:
                complete.add(state)
                pending.append(state)
    return "".join(masked)


def mask_toml(source):
    """Blank the comments of a TOML lakefile without moving offsets or newlines. String text stays
    as code: option names and compiler arguments are strings there."""
    masked = list(source)
    pos = 0
    while pos < len(source):
        quote = next((q for q in ('"""', "'''", '"', "'") if source.startswith(q, pos)), None)
        if quote:
            end = pos + len(quote)
            while not source.startswith(quote, end):
                if end >= len(source) or (len(quote) == 1 and source[end] == "\n"):
                    raise ValueError(f"unterminated string at offset {pos}")
                end += 2 if quote[0] == '"' and source[end] == "\\" else 1
            pos = end + len(quote)
        elif source[pos] == "#":
            end = source.find("\n", pos)
            end = len(source) if end < 0 else end
            masked[pos:end] = " " * (end - pos)
            pos = end
        else:
            pos += 1
    return "".join(masked)


def decide_native(words, start):
    """Scan only adjacent config items, not Lean terms or tactic elaboration."""
    pos = start + 1
    native = False
    while pos < len(words):
        if words[pos] in {"+", "-"} and pos + 1 < len(words):
            native |= words[pos:pos + 2] == ["+", "native"]
            pos += 2
        elif pos + 2 < len(words) and words[pos] == "(" and words[pos + 2] == ":=":
            name = words[pos + 1]
            end, depth = pos + 3, 1
            while end < len(words) and depth:
                depth += (words[end] == "(") - (words[end] == ")")
                end += 1
            if depth:
                raise ValueError("unterminated decide configuration")
            # Any whole config may compute native=true. Do not try to evaluate it here.
            # Likewise, only the literal false is accepted for an explicit native field.
            native |= name == "config" or (
                name == "native" and words[pos + 3:end - 1] != ["false"])
            pos = end
        else:
            break
    return native


def aesop_rule_safety(words, index):
    """The safety marker in an Aesop attribute controls search, not Lean's trust boundary."""
    return index >= 3 and words[index - 3:index] in (
        ["attribute", "[", "aesop"],
        ["@", "[", "aesop"],
    )


native_sites, replacement_sites, unsafe_sites, import_sites, carrier_import_sites = (
    defaultdict(list) for _ in range(5)
)
errors = []
token_pattern = re.compile(r"«[^»]*»|[\w']+|:=|[^\s]", re.UNICODE)
# `axiom` is a keyword, so the token declares an axiom wherever it stands: after `set_option ...
# in`, after another command on the same line, or in a syntax quotation. `Declaration.axiomDecl`
# declares one through the kernel. Lean 3's `constant` is caught at the start of a line, after
# attributes and modifiers.
unproved_keywords = {"axiom"}
# With the option `debug.skipKernelTC`, or through `addDeclWithoutChecking` or `addDeclCore`, a
# theorem enters the environment without the kernel's check and is not an axiom, so neither the
# compiled audit nor `#print axioms` shows it. Only `kernel-replay.sh` would.
unproved_names = {"axiomDecl", "skipKernelTC", "addDeclWithoutChecking", "addDeclCore"}
unproved = re.compile(
    r"(?m)^\s*(?:@\[[^]]*\]\s*)*"
    r"(?:(?:private|protected|public|local|scoped|noncomputable|unsafe|partial)\s+)*"
    r"(?:constant|constants)\b")


def scan(path, source, sites):
    """Report the unproved declarations and proof placeholders of one source as errors, and
    record its trust sites in `sites`, one list for each kind."""
    found = []
    newlines = [-1] + [match.start() for match in re.finditer("\n", source)]

    def location(offset):
        line = bisect_right(newlines, offset - 1)
        return f"{path}:{line}:{offset - newlines[line - 1]}"

    if path.endswith(".toml"):
        masked = mask_toml(source)
    else:
        masked = mask_lean(source, keep_strings=Path(path).name == "lakefile.lean")
    tokens = list(token_pattern.finditer(masked))
    # Quoted identifiers can spell the same attribute, module or config field name.
    words = [token[0].removeprefix("«").removesuffix("»") for token in tokens]
    for hit in unproved.finditer(masked):
        found.append(f"{location(hit.end())}: unproved declaration")
    for index, word in enumerate(words):
        where = location(tokens[index].start())
        # A quoted `«axiom»` and a name after a dot, such as `ConstantKind.axiom`, are
        # identifiers, not the keyword.
        after_dot = index > 0 and tokens[index - 1][0] == "." and (
            tokens[index - 1].end() == tokens[index].start())
        if (tokens[index][0] in unproved_keywords and not after_dot) or word in unproved_names:
            found.append(f"{where}: unproved declaration")
        # In a dotted name such as the option `linter.style.admit` the two keywords are components.
        component = after_dot and index > 1 and re.fullmatch(r"[\w']+", tokens[index - 2][0]) and (
            tokens[index - 2].end() == tokens[index - 1].start())
        if word == "sorryAx" or (word in {"sorry", "admit"} and not component):
            found.append(f"{where}: proof placeholder {word}")
        if word == "unsafe" and not aesop_rule_safety(words, index):
            sites["unsafe"].append(where)
        if word in {"native_decide", "bv_decide", "bv_check"} or (
                word == "decide" and decide_native(words, index)):
            sites["native"].append(where)
        if word in {"implemented_by", "extern"}:
            before = index - 1
            while before >= 1 and words[before] == ".":
                before -= 2
            if before >= 0 and words[before] in {"local", "scoped"}:
                before -= 1
            # Attribute entries may start after '[' or a comma, with any whitespace.
            # A similarly shaped ordinary list is deliberately flagged for review too.
            if before >= 0 and words[before] in {"[", ","}:
                sites["replacement"].append(where)
        if word == "import":
            after = index + 1
            if after < len(words) and words[after] == "all":
                after += 1
            end = after + 1
            while end + 1 < len(words) and words[end] == ".":
                end += 2
            imported_module = "".join(words[after:end])
            if imported_module == unchecked_module:
                sites["import"].append(where)
            if imported_module == carrier_module:
                sites["carrier"].append(where)
    return found


# The scan first checks itself: an axiom or a placeholder is found wherever it stands, an
# identifier, a comment or a string that spells the word is not one, and a brace group in a string
# literal counts as code, since Lean interpolates a string after `s!`, `m!`, `throwError` and other
# macros. An unmatched brace or a quote inside a hole hides nothing that follows. In a lakefile,
# Lean or TOML, an option in a string counts and one in a comment does not.
lakefile_cases = (
    ("lakefile.lean", "moreLeanArgs := #[\"-Ddebug.skipKernelTC=true\"] -- axiom", 1, 0),
    ("lakefile.toml", "moreLeanArgs = [\"-Ddebug.skipKernelTC=true\"] # axiom", 1, 0),
    ("lakefile.toml", "name = 'floatlib' # debug.skipKernelTC, sorry", 0, 0),
)
for path, snippet, unproved_count, native_count in [("self-test", *case) for case in (
    ("axiom a : True", 1, 0),
    ("set_option autoImplicit false in axiom a : True", 1, 0),
    ("def a : Nat := 1 axiom b : True", 1, 0),
    ("open Nat in\n@[simp] private axiom c : True", 1, 0),
    ("macro \"m\" : command => `(axiom d : True)", 1, 0),
    ("run_cmd Lean.addDecl (.axiomDecl declaration)", 1, 0),
    ("example : False := by admit", 1, 0),
    ("example : False := _root_.sorryAx _", 1, 0),
    ("def options := #[⟨`weak.linter.style.admit, true⟩]", 0, 0),
    ("set_option debug.skipKernelTC true in theorem a : False := bogus", 1, 0),
    ("#eval env.addDeclWithoutChecking declaration", 1, 0),
    ("def «axiom» : Nat := 1 -- axiom\n/- axiom -/ #eval \"axiom\" ++ s!\"{1}\"", 0, 0),
    ("def kind : Lean.ConstantKind → Bool\n  | .axiom => Lean.ConstantKind.axiom == .thm", 0, 0),
    ("example : True := by native_decide", 0, 1),
    ("#eval (\"{native_decide}\" : String)", 0, 1),
    ("def s := \"{\"\naxiom a : False\nexample : True := by native_decide\ndef t := \"}\"", 1, 1),
    ("def s := \"{\"\nexample : False := by sorry", 1, 0),
    ("def s := \"}\"\naxiom a : False\ndef t := s!\"{s ++ \"{\"}\"\naxiom b : False", 2, 0),
    ("#eval s!\"{'\"'}\"\naxiom a : False -- \"", 1, 0),
)] + list(lakefile_cases):
    sites = defaultdict(list)
    found = scan(path, snippet, sites)
    if (len(found), len(sites["native"])) != (unproved_count, native_count):
        errors.append(f"trust-surface self-test: {snippet!r} gives {len(found)} unproved "
                      f"declarations and {len(sites['native'])} native sites, expected "
                      f"{unproved_count} and {native_count}")

for path in sys.argv[1:]:
    sites = defaultdict(list)
    try:
        errors.extend(scan(path, Path(path).read_text(), sites))
    except ValueError as error:
        errors.append(f"{path}: lexical trust scan failed: {error}")
    for kind, table in (("native", native_sites), ("replacement", replacement_sites),
                        ("unsafe", unsafe_sites), ("import", import_sites),
                        ("carrier", carrier_import_sites)):
        if sites[kind]:
            table[path].extend(sites[kind])


def check_counts(label, actual, allowed):
    counts = Counter({path: len(sites) for path, sites in actual.items()})
    for path in sorted(counts.keys() | allowed.keys()):
        expected = allowed.get(path, 0)
        if counts[path] != expected:
            sites = ", ".join(actual.get(path, [])) or "none"
            errors.append(f"{label} allowlist mismatch: {path} expected {expected}, "
                          f"found {counts[path]}; sites: {sites}")
    return f"{label} allowlist passed ({sum(counts.values())} approved sites)."


summaries = [
    check_counts("native_decide", native_sites, allowed_native),
    check_counts("implemented_by/extern", replacement_sites, allowed_replacements),
    check_counts("unsafe", unsafe_sites, allowed_unsafe),
    check_counts("NativeFPU.Unchecked import", import_sites, allowed_imports),
    check_counts("native 16-bit carrier import", carrier_import_sites, allowed_carrier_imports),
]
if errors:
    print("\n".join(errors), file=sys.stderr)
    sys.exit(1)
print("\n".join(summaries))
PYTHON

# The compiled audit checks the declarations of the modules it imports. Follow its imports
# through the sources: a library module that they do not reach would never be audited. Only the
# unchecked host-FPU module stays outside.
audit_module=FloatLibTests.Conformance.Trust.Axioms
unaudited_modules="$(
  comm -23 \
    <(
      floatlib_source_files |
        awk '$0 == "FloatLib.lean" || /^FloatLib\//' |
        while IFS= read -r source; do
          floatlib_source_module "$source"
        done |
        grep -vxF "$FLOATLIB_UNCHECKED_MODULE" |
        LC_ALL=C sort -u
    ) \
    <(floatlib_source_files | floatlib_reachable_modules "$audit_module")
)"
if [[ -n "$unaudited_modules" ]]; then
  printf '%s\n' "$unaudited_modules" >&2
  printf 'trust-surface check failed: %s\n' \
    "library modules are outside the imports of the axiom audit ($audit_module)" >&2
  exit 1
fi
printf '%s\n' 'Axiom audit imports reach every library module but the unchecked host-FPU module.'

# The compiled audit checks the axioms of loaded FloatLib declarations and verifies that the
# permitted compiler replacement has its unconditional equality proof.
if [[ "$source_only" -eq 1 ]]; then
  printf '%s\n' 'FloatLib source trust-surface audit passed; Lean axiom compilation skipped.'
  exit 0
fi
floatlib_test_lake build FloatLibTests.Conformance.Trust.Axioms

# The audit holds what its imports export, so a private constant that no declaration uses is not
# among its declarations. A plain file loads every level of every module it imports. This one
# imports the lint roots of `lakefile.lean`, whose import closures hold every library module
# (`architecture.sh`), and fails on a constant of a `FloatLib` module that the kernel holds as an
# axiom. Lean keeps a declaration that its kernel rejects as an axiom, so a command that catches
# the rejection and goes on would leave one behind.
mapfile -t lint_roots < <(
  awk '/^def lintRoots/ { inside = 1 } inside { print } inside && /\]/ { exit }' lakefile.lean |
    grep -oE '"FloatLib[A-Za-z0-9_.]*"' |
    tr -d '"'
)
[[ "${#lint_roots[@]}" -gt 0 ]] ||
  { printf 'trust-surface check failed: lakefile.lean names no lint root\n' >&2; exit 1; }
floatlib_lake build "${lint_roots[@]}"
scan="$(mktemp -d "${TMPDIR:-/tmp}/floatlib-axioms.XXXXXX")"
trap 'rm -rf -- "$scan"' EXIT
{
  printf 'import %s\n' "${lint_roots[@]}"
  cat <<'LEAN'
open Lean Elab Command in
run_cmd liftCoreM do
  let environment ← getEnv
  let modules := environment.header.moduleNames
  let mut constants : Nat := 0
  let mut found : Array Name := #[]
  let names := environment.constants.map₁.foldl (init := #[]) fun names name _ => names.push name
  for name in names do
    let some index := environment.getModuleIdxFor? name | continue
    unless (`FloatLib).isPrefixOf modules[index.toNat]! do continue
    constants := constants + 1
    if let some (.axiomInfo _) := environment.checked.get.find? name then found := found.push name
  unless found.isEmpty do
    throwError "constants of the library that the kernel holds as axioms: {found}"
  if constants == 0 then throwError "no constant of a FloatLib module is loaded"
  IO.println s!"No axiom among the {constants} constants of the library, private ones included."
LEAN
} > "$scan/AxiomConstants.lean"
floatlib_lake env lean "$scan/AxiomConstants.lean" ||
  { printf 'trust-surface check failed: a constant of the library is an axiom\n' >&2; exit 1; }

printf '%s\n' 'FloatLib proof trust-surface audit passed.'
