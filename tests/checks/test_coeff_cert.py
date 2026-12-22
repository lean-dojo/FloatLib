"""Check the certificates of scripts/coeff_cert.py where the margin above the bound is small."""

import contextlib
import importlib.util
import io
from pathlib import Path
import runpy
import tempfile
import unittest


SCRIPT = Path(__file__).resolve().parents[2] / "scripts" / "coeff_cert.py"

# A polynomial of degree 12 with the minimum 4.472593276836977 on [-2, 1/2].
POWER = """75/16 -1 29/32 83/128 -13/256 -21/512 23/256 27/2048 33/2048 5/1024 41/8192 5/16384
-81/65536"""


@unittest.skipUnless(importlib.util.find_spec("flint") or importlib.util.find_spec("mpmath"),
                     "the root finder needs python-flint or mpmath")
class CloseBound(unittest.TestCase):
    def test_default_options(self):
        """A bound 1e-6 below the minimum has a certificate with the default options."""
        script = runpy.run_path(str(SCRIPT))
        with tempfile.TemporaryDirectory() as directory:
            coefficients = Path(directory, "power.txt")
            coefficients.write_text("\n".join(POWER.split()) + "\n")
            output = Path(directory, "lower.txt")
            with contextlib.redirect_stdout(io.StringIO()):
                script["main"]([str(coefficients), "--interval", "-2", "1/2",
                                "--lower", "4.47259227", "-o", str(output)])
            self.assertTrue(output.read_text().strip())


if __name__ == "__main__":
    unittest.main()
