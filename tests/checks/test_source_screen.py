"""Test declaration boundaries, native-width projection, and its marker vocabulary."""

from pathlib import Path
import runpy
import unittest


screen = runpy.run_path(str(Path(__file__).with_name("source-screen.py")))
split = screen["split_declaration"]


class DeclarationBoundary(unittest.TestCase):
    def test_local_bindings_in_statement(self):
        for signature in (
            " (value : Nat) : let n := value + 1; let m := n + 2; n ≤ m ",
            " : lhs = let result := f (offset := 1); result ",
            " : let key : let ty := Nat; Type := Nat; key = Nat ",
            " : let ⟨left, right⟩ := pair; left ≤ right ",
            " : letI witness := inst; haveI ok := instOk; have bound := f ok; P bound ",
        ):
            with self.subTest(signature=signature):
                self.assertEqual(split(signature + ":= proof"), (signature, " proof"))

    def test_same_and_distinct_conclusions(self):
        prefix = " (value : Nat) : let n := value + 1; "
        left, right = prefix + "n > 0 ", prefix + "value < n "
        self.assertNotEqual(split(left + ":= by omega")[0], split(right + ":= by omega")[0])
        self.assertEqual(split(left + ":= by omega")[0], split(left + ":= Nat.zero_lt_succ _")[0])

    def test_no_declaration_separator(self):
        for fragment in (" : Nat", " : Nat → Nat\n  | n => let result := n; result",
                         " : Nat → M Nat\n  | n => do\n    let k ← get n\n    let r := k\n    pure r"):
            with self.subTest(fragment=fragment):
                self.assertEqual(split(fragment), (fragment, ""))

    def test_equation_clause_separators(self):
        prefix = " : Nat → Nat\n  | n => by obtain ⟨a, b⟩ "
        self.assertEqual(split(prefix + ":= pair n"), (prefix, " pair n"))
        prefix = " : Nat → Nat\n  | n => aux n\n  "
        self.assertEqual(split(prefix + "where aux := id"), (prefix, " aux := id"))

    def test_nonbinding_tokens(self):
        signature = ' (name : String := "let := where") : P «let» Thing.let letter wherever '
        self.assertEqual(split(signature + ":= by exact proof"), (signature, " by exact proof"))
        self.assertEqual(split(" : Carrier where\n  field := value"),
                         (" : Carrier ", "\n  field := value"))

    def test_character_literals_do_not_change_the_declaration_boundary(self):
        for literal in ("'['", "')'", "'⟨'", "'\"'", r"'\''", r"'\u005b'"):
            with self.subTest(literal=literal):
                signature = f" (key' : Char := {literal}) : key' = {literal} "
                self.assertEqual(split(signature + ":= by rfl"), (signature, " by rfl"))


class NativeWidthProjection(unittest.TestCase):
    vocabulary = [("NativeFloat", "Float32", "Float"), ("nativeFormat", "binary32", "binary64")]

    def project(self, text):
        return screen["project_native_widths"](screen["strip_comments"](text), self.vocabulary, "sample.lean")

    def test_adjacent_pairs_and_positions(self):
        text = ("/- first line\n /- nested -/ -/\nnamespace Sample\n"
                "native_width_pair\n  /-- Narrow. -/ left and /-- Wide. -/ right where\n"
                "@[simp] theorem nativeLaw : Good .nativeFormat := proofNativeFloat\n"
                "native_width_pair in\nprivate def useNativeFloat := (A.nativeLaw, «NativeFloat», \"--NativeFloat\")\n"
                "native_width_pair in\nnative_rule otherNativeFloat : src NativeFloat into dst := law\nend Sample")
        projected, lines = self.project(text)
        rows = [(row['full_name'], lines[row['line'] - 1]) for row in screen['declarations'](projected, 'sample.lean')]
        self.assertEqual(rows, [('Sample.left', 6), ('Sample.right', 6),
                                ('Sample.useFloat32', 8), ('Sample.useFloat', 8)])
        self.assertIn('@[simp] theorem left : Good .binary32 := proofFloat32', projected)
        self.assertIn('(A.nativeLaw, «Float», "--NativeFloat")', projected)
        self.assertIn('native_rule otherFloat32 : src Float32 into dst := law', projected)
        self.assertNotIn('native_width_pair', projected)

    def test_unsupported_commands(self):
        for command in ('native_width_pair a and b where\nexample : True := trivial',
                        'native_width_pair a and b where\ntheorem wrong : True := trivial',
                        'native_width_pair in\nabbrev cNativeFloat := Nat',
                        'native_width_pair in\nnative_width_pair in\nexample := True',
                        'set_option hygiene false in native_width_pair in\ndef cNativeFloat := Nat',
                        'native_width_pair in\ndef cNativeFloat := `nativeFloat',
                        'native_width_pair in\ndef cNativeFloat : Nat :=\nvalueNativeFloat',
                        'native_width_pair in\ndef cNativeFloat : Nat → Nat\n| n => n',
                        'native_width_pair in\ndef cNativeFloat := s!"{NativeFloat}"'):
            with self.subTest(command=command), self.assertRaises(ValueError):
                self.project(command)

    def test_multiline_string_is_not_a_command(self):
        text = 'def sample := "a\nnative_width_pair in\nb"\n'
        projected, positions = self.project(text)
        self.assertEqual(projected, text)
        self.assertEqual(positions, [1, 2, 3, 4])

    def test_quote_characters_do_not_hide_a_pair(self):
        text = ("def quote := '\"' -- first character\n"
                "native_width_pair in\ndef useNativeFloat := '\"'\n")
        projected, _ = self.project(text)
        self.assertNotIn('first character', projected)
        self.assertIn("def useFloat32 := '\"'", projected)
        self.assertIn("def useFloat := '\"'", projected)

    def test_named_pair_at_eof(self):
        text = ('native_width_pair /-- A -/ left and /-- B -/ right where\n'
                'theorem nativeLaw : P X.nativeLaw := proofNativeFloat')
        projected, positions = self.project(text)
        self.assertEqual(projected, 'theorem left : P X.nativeLaw := proofFloat32\n'
                         'theorem right : P X.nativeLaw := proofFloat')
        self.assertEqual(positions, [2, 2])

    def test_unused_generated_name(self):
        from unittest.mock import patch
        source = ('namespace Demo\nnative_width_pair\n /-- A -/ left and /-- B -/ right where\n'
                  'theorem nativeLaw : True := trivial\nexample : True := left\nend Demo\n')
        files = {'FloatLib/Test.lean': source, 'FloatLib/Floats/Formats/IEEE754/Native/Width.lean':
                 'private def nativeVocabulary : Array _ := #[("NativeFloat", "Float32", "Float")]'}
        with patch.dict(screen['screen'].__globals__, sources=lambda *_: files):
            _, _, unused = screen['screen'](None, None)
        self.assertEqual([row['full_name'] for row in unused], ['Demo.right', 'nativeVocabulary'])

    def test_invalid_vocabulary(self):
        for entries in ('[]', '[("A", "B")]', '[("A", "A2", "C")]',
                        '[("A", "B", "C"), ("A", "D", "E")]', '[("A", foo, "B")]'):
            with self.subTest(entries=entries), self.assertRaises((ValueError, SyntaxError)):
                screen['native_vocabulary']({'FloatLib/Floats/Formats/IEEE754/Native/Width.lean':
                    'private def nativeVocabulary : Array _ := #' + entries})


if __name__ == "__main__":
    unittest.main()
