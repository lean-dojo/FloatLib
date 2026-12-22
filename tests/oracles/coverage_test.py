#!/usr/bin/env python3
"""Check that an oracle rejects a producer that leaves out its corpus.

An oracle that only counts mismatches passes on an empty stream. Each case here runs a checker on a
producer that prints nothing, or on a stream with one correct vector, and expects a failure. It
needs a C compiler and MPFR.
"""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
SILENT = shutil.which("true")


class EmbeddedCoverage(unittest.TestCase):
    def reject(self, script, *arguments):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "report.json"
            result = subprocess.run(
                [sys.executable, "-B", str(HERE / script), SILENT, "--output", str(output),
                 *(argument.replace("DIR", directory) for argument in arguments)],
                capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn('"coverage_complete": false', output.read_text())

    def test_fixed_point(self):
        for mode in ([], ["--policy"], ["--interface"]):
            with self.subTest(mode=mode):
                self.reject("embedded_fixed_point.py", "--width", "1", *mode)

    def test_text(self):
        self.reject("embedded_text.py", "--width", "1", "--corpus", "DIR/corpus.json")

    def test_constant(self):
        self.reject("embedded_constant.py", "--corpus", "DIR/corpus.json")


class MPFRCoverage(unittest.TestCase):
    def reject(self, name, stream):
        with tempfile.TemporaryDirectory() as directory:
            program = Path(directory) / name
            subprocess.run(["cc", "-std=c11", str(HERE / f"{name}_mpfr_oracle.c"),
                            "-lmpfr", "-lgmp", "-o", str(program)], check=True)
            result = subprocess.run([str(program)], input=stream, capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("incomplete MPFR vector stream", result.stderr)

    def test_primitives(self):
        self.reject("primitive", "")
        one, two = 0x3F800000, 0x40000000
        self.reject("primitive", "\t".join(map(str, [
            "one", "add", "nearestEven", 8, 23, 127, two, two, 0, 0, 0, 0, 0, 2, one, one])) + "\n")

    def test_reductions(self):
        self.reject("reduction", "")


if __name__ == "__main__":
    unittest.main()
