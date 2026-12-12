"""Check each historical (module, name) pair with only that module imported.

To audit the manifest, pass --compare-builds and the lib/lean directories of
two clean builds, old then new. The pairs come from public compiled objects,
not from source namespaces. They include generated declarations such as
`congr_simp` and `eq_def`; a name can occur in more than one old object.
"""

import argparse
from pathlib import Path
import subprocess


def origins(directory):
    root = directory / "FloatLib.olean"
    if not root.is_file():
        raise ValueError(f"not a built FloatLib library: {directory}")
    objects = [root, *sorted((directory / "FloatLib").rglob("*.olean"))]
    paths = [f"{'.'.join(path.relative_to(directory).with_suffix('').parts)}\t{path}"
             for path in objects]
    result = subprocess.run(["lean", "--run", str(Path(__file__).with_name("DeclarationOrigins.lean"))],
                            input="\n".join(paths) + "\n", text=True, stdout=subprocess.PIPE, check=True)
    return {tuple(line.split("\t")) for line in result.stdout.splitlines()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare-builds", nargs=2, type=Path, metavar=("OLD_LIB", "NEW_LIB"))
    args = parser.parse_args()
    manifest = Path(__file__).with_suffix(".txt").read_text()
    cases = set()
    clients = {}
    for block in manifest.strip().split("\n\n"):
        module, *names = block.splitlines()
        if module in clients or not names or not module.startswith("FloatLib."):
            raise ValueError(f"invalid group: {module}")
        client = ["module", f"public import {module}", "noncomputable section"]
        if len(set(names)) != len(names):
            raise ValueError(f"duplicate name in {module}")
        for index, line in enumerate(names):
            if not line.startswith("  ") or len(line.split()) != 1:
                raise ValueError(f"invalid name in {module}: {line}")
            cases.add((module, line.strip()))
            client.append(f"public abbrev importWitness{index} := @{line.strip()}")
        clients[module] = client
    if args.compare_builds:
        old, new = map(origins, args.compare_builds)
        missing = (old - new) - cases
        if missing:
            raise SystemExit("Untested historical declarations:\n" +
                             "\n".join(f"{module}\t{name}" for module, name in sorted(missing)))
        print(f"Covered all {len(old - new)} changed declaration origins.", flush=True)
    for module, client in clients.items():
        result = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"],
                                input="\n".join(client) + "\n", text=True)
        if result.returncode:
            raise SystemExit(f"single-import check failed: {module}")
    print(f"Single-import checks passed: {len(cases)} historical module/name pairs "
          f"({len({name for _, name in cases})} distinct names in {len(clients)} modules).")


if __name__ == "__main__":
    main()
