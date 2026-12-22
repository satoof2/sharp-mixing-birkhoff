"""Fast regression tests for the audit tooling. No built Lean artifacts needed."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from contextlib import redirect_stdout
from io import StringIO

from audit_imports import LIBRARY, SUPPLEMENT, audit_local, header_imports
from verify import (STANDARD, WINDOW, check_index, check_scopes, compare, json_text, new_output,
                    parse_inventory)


class ImportTests(unittest.TestCase):
    def test_only_header(self):
        source = """module
        prelude
        /- import Bad /- nested -/ -/
        public meta import Alpha
        import all /- hidden -/ Beta.Glue
        -- import Bad
        public import Gamma
        def x := "import Bad"
        import Bad
        """
        self.assertEqual(list(header_imports(source)), ["Alpha", "Beta.Glue", "Gamma"])

    def test_supplement_separation(self):
        graph = {LIBRARY: ["BirkhoffMix.A"], "BirkhoffMix.A": [], SUPPLEMENT: []}
        with redirect_stdout(StringIO()):
            audit_local(set(graph), graph.__getitem__)
        for broken in ([LIBRARY], [SUPPLEMENT], ["BirkhoffMix.Absent"]):
            graph["BirkhoffMix.A"] = broken
            with self.assertRaises(ValueError):
                audit_local(set(graph), graph.__getitem__)


class InventoryTests(unittest.TestCase):
    sample = """AUDIT_IMPORT BirkhoffMix
AUDIT_IMPORT BirkhoffMix.Audit
AUDIT_DECL test BirkhoffMix.Audit 123
AUDIT_TYPE test : ∀ x : ℕ,
  x = x
AUDIT_AXIOMS test : [Classical.choice,
 Quot.sound]
AUDIT_OK: 1 declarations; 1 owning modules; only propext/Classical.choice/Quot.sound
"""
    modules = {LIBRARY, LIBRARY + ".Audit"}

    def test_multiline(self):
        row = parse_inventory(self.sample, self.modules)["test"]
        self.assertEqual(row["axioms"], ["Classical.choice", "Quot.sound"])
        self.assertEqual(row["type_hash"], "123")
        self.assertIn("x = x", row["type"])

    def test_bad_records(self):
        for old, new in (("Classical.choice", "sorryAx"), ("AUDIT_DECL", "MISSING"),
                         ("AUDIT_AXIOMS test", "AUDIT_AXIOMS other"), ("1 declarations", "2 declarations"),
                         ("AUDIT_IMPORT BirkhoffMix\n", ""), ("1 owning", "2 owning"),
                         ("AUDIT_OK", "AUDIT_TYPE extra : Prop\nAUDIT_OK")):
            with self.subTest(new=new), self.assertRaises(ValueError):
                parse_inventory(self.sample.replace(old, new), self.modules)

    def test_supplement_cannot_change_existing_types(self):
        row = parse_inventory(self.sample, self.modules)["test"]
        standard = dict.fromkeys(STANDARD, row)
        full = {**standard, **dict.fromkeys(WINDOW, dict(row, owner=SUPPLEMENT))}
        check_scopes(standard, full)
        full[next(iter(STANDARD))] = dict(row, type_hash="124")
        with self.assertRaises(ValueError):
            check_scopes(standard, full)

    def test_theorem_links(self):
        table = "\n".join(
            f"| 1.{n} | intro.tex:{n} | test | [`a`](BirkhoffMix/Audit.lean) |"
            for n in range(1, 40)
        )
        data = {"BirkhoffMix.a": {"owner": "BirkhoffMix.Audit"}}
        self.assertEqual(len(check_index(table, data)), 39)
        with self.assertRaises(ValueError):
            check_index(table.replace("Audit.lean", "Other.lean"), data)
        with self.assertRaises(ValueError):
            check_index(table.replace("1.2 ", "1.1 "), data)

    def test_new_output_and_comparison(self):
        with TemporaryDirectory() as directory:
            ref = new_output(Path(directory) / "ref")
            out = new_output(Path(directory) / "out")
            with self.assertRaises(FileExistsError):
                new_output(ref)
            for target in (ref, out):
                for name in ("inputs", "revisions", "standard", "all", "window", "index"):
                    (target / (name + ".json")).write_text("{}")
            (ref / "report.json").write_text(json_text({"status": "passed"}))
            compare(ref, out)
            (out / "all.json").write_text(json_text({"missing": 1}))
            with self.assertRaises(ValueError):
                compare(ref, out)


if __name__ == "__main__":
    unittest.main()
