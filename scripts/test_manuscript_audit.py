import tempfile
import unittest
from pathlib import Path

from manuscript_guard import Snapshot
from manuscript_reader import extract
from statement_alignment import compare

SOURCE = r"""\begin{theorem}\label{thm:one}
% \begin{lemma}\label{fake}\end{lemma}
A statement.
\begin{equation}\label{eq:one} 1=1 \end{equation}
\end{theorem}
\begin{lemma}\label{lem:two} Another. \end{lemma}
"""
MAPPING = "type\tlabel\tmanuscript_line\n" + \
          "theorem\tthm:one\t1\nlemma\tlem:two\t6\n"


class AuditTests(unittest.TestCase):
    def test_extract_and_compare(self):
        r = compare(SOURCE, MAPPING)
        self.assertEqual(r["counts"], {"theorem": 1, "lemma": 1})
        self.assertEqual(r["issues"], [])
        self.assertFalse(r["semantic_alignment_certified"])
        self.assertFalse(r["mathematical_correctness_certified"])
        self.assertEqual(r["statements"][0]["labels"], ["thm:one"])

    def test_missing_label(self):
        r = compare(SOURCE.replace(r"\label{lem:two}", ""), MAPPING)
        self.assertIn("mapping_label_not_found", [x["kind"] for x in r["issues"]])

    def test_duplicate_label(self):
        r = compare(SOURCE.replace("lem:two", "thm:one"), MAPPING)
        self.assertIn("duplicate_source_label", [x["kind"] for x in r["issues"]])

    def test_line_mismatch(self):
        r = compare("\n" + SOURCE, MAPPING)
        self.assertEqual([x["kind"] for x in r["issues"]], ["line_mismatch"] * 2)

    def test_unbalanced_and_external_input(self):
        for text in [r"\begin{lemma}", r"\input{other}"]:
            with self.assertRaises(ValueError):
                extract(text)

    def test_snapshot(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "paper.tex"
            p.write_bytes(SOURCE.encode())
            s = Snapshot.read(p)
            s.require_expected(s.digest)
            s.require_unchanged()
            self.assertEqual(p.read_bytes(), SOURCE.encode())
            with self.assertRaises(ValueError):
                s.require_expected("0" * 64)
            p.write_bytes(b"changed by author")
            with self.assertRaises(ValueError):
                s.require_unchanged()

    def test_duplicate_mapping(self):
        with self.assertRaises(ValueError):
            compare(SOURCE, MAPPING + "lemma\tlem:two\t6\n")


if __name__ == "__main__":
    unittest.main()
