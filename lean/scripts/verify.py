#!/usr/bin/env python3
"""Build and audit BirkhoffMix, then check the supplementary window separately."""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path

from audit_imports import LIBRARY, ROOT, SUPPLEMENT, header_imports, local_modules

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BKL_BOUND = "FunctionalInequalities.KLS.BKL.Localization.exists_isotropicBound"
WINDOW = {
    LIBRARY + "." + name for name in (
        "dimensionFreeIsotropicPI", "windowBKL_bounds",
        "windowBKL_unconditional", "windowBKL_start_unconditional",
    )
}
STANDARD = {
    LIBRARY + ".Audit." + name for name in (
        "vanish", "early_time", "gap", "continuous", "continuous_step", "continuous_ratio", "standard_window",
        "standard_window_start", "segment_density", "segment_endpoint",
        "profile", "profile_sup", "crossing", "discrete",
    )
} | {"BirkhoffMix.Iterated." + name for name in ("first_passage", "diagonal_diverges")}
VERBOSE = ["-DbirkhoffAudit.printTypes=true", "-Dpp.universes=true"]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def json_text(obj):
    return json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=False) + "\n"


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inputs():
    files = [
        "lakefile.toml", "lake-manifest.json", "lean-toolchain", "KlsLean/lakefile.lean",
        "KlsLean/lake-manifest.json", "KlsLean/lean436.patch", "KlsLean/KlsLean.lean",
        "Audit.lean", "SetupChecks.lean", "DelmotteChecks.lean", "THEOREMS.md",
    ]
    files += [name.replace(".", "/") + ".lean" for name in local_modules()]
    files += [str(p.relative_to(ROOT)) for p in (ROOT / "scripts").iterdir()
              if p.suffix in {".lean", ".py"}]
    return {name: sha256(ROOT / name) for name in sorted(files)}


def git(directory, *args):
    return subprocess.check_output(
        ["git", "--no-optional-locks", "-C", str(directory), *args], text=True
    ).rstrip("\n")


def check_packages(before=False):
    """Reject wrong revisions and changes to package sources, record other differences."""
    manifest = read_json(ROOT / "lake-manifest.json")
    packages, changes = {}, {}
    for entry in manifest["packages"]:
        if entry["type"] == "path":
            require(entry["dir"] == "KlsLean", "Unexpected local dependency")
            continue
        name = entry["name"].strip("«»")
        directory = ROOT / manifest["packagesDir"] / name
        if before and not directory.exists():
            continue
        require((directory / ".git").exists(), f"Missing Git checkout for {name}")
        rev = git(directory, "rev-parse", "HEAD")
        require(rev == entry["rev"], f"Wrong revision for {name}: {rev}")
        packages[name] = rev
        dirty = git(directory, "status", "--porcelain", "--untracked-files=all")
        if dirty:
            source = git(directory, "status", "--porcelain", "--untracked-files=all",
                         "--", "*.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain")
            require(not source, f"Modified sources or configuration in {name}: {source}")
            changes[name] = dirty.splitlines()
    if not before:
        config = (ROOT / "KlsLean/lakefile.lean").read_text(encoding="utf-8")
        for key in ("revision", "patchedTree"):
            value = re.search(r'private def ' + key + r' := "([a-f0-9]{40})"', config)
            require(value, "No pin for KlsLean." + key)
            packages["KlsLean." + key] = value[1]
        checkout = ROOT / "KlsLean/.lake" / packages["KlsLean.patchedTree"]
        require(git(checkout, "rev-parse", "HEAD") == packages["KlsLean.revision"],
                "Wrong KLS revision")
        require(git(checkout, "write-tree") == packages["KlsLean.patchedTree"],
                "Unexpected patched KLS tree")
        require(not git(checkout, "diff", "--name-only"), "Unstaged changes to KLS")
        require(not git(checkout, "ls-files", "--others", "--exclude-standard", "--", "*.lean"),
                "Untracked Lean sources in KLS")
    return packages, changes


def check_compat():
    """Undo only the four discrete Doob renames, the local import and provenance."""
    upstream = ROOT / ".lake/packages/FormalPapers/PaperLib/Probability/Martingale"
    local = ROOT / "BirkhoffMix/Compat"
    renames = ("eLpNorm_partialSups_le", "integral_rpow_partialSups_le",
               "eLpNorm_partialSups_norm_le", "integral_rpow_partialSups_norm_le")
    for name in ("ConvexComposition.lean", "ContinuousLpDoob.lean"):
        text = (local / name).read_text(encoding="utf-8")
        text = re.sub(r"/- Compatibility copy of FormalPapers revision.*?-/\n\n",
                      "", text, count=1, flags=re.S)
        for term in renames:
            text = text.replace(term + "_birkhoffCompat", term)
        text = text.replace("import BirkhoffMix.Compat.ConvexComposition",
                            "import PaperLib.Probability.Martingale.ConvexComposition")
        require(text == (upstream / name).read_text(encoding="utf-8"),
                "Unexpected difference from FormalPapers in " + name)


def axioms(text):
    names = sorted(a.strip() for a in text.split(",") if a.strip())
    require(set(names) <= ALLOWED, f"Unexpected axioms: {names}")
    return names


def parse_inventory(text, expected):
    """Match every Lean record once. Check module coverage independently of counts."""
    totals = re.findall(r"^AUDIT_OK: (\d+) declarations; (\d+) owning modules;", text, re.M)
    require(len(totals) == 1, "Missing or duplicate audit summary")
    count, owners = map(int, totals[0])
    modules = set(re.findall(r"^AUDIT_IMPORT (\S+)$", text, re.M))
    require(modules == expected, f"Import mismatch: {sorted(modules ^ expected)}")
    tag = re.compile(r"^AUDIT_DECL (\S+) (\S+) (\d+)\n"
                     r"AUDIT_TYPE \1 : (.*?)^AUDIT_AXIOMS \1 : \[([^\]]*)\]$", re.M | re.S)
    rows = {}
    for name, owner, fingerprint, pretty, ax in tag.findall(text):
        require(name not in rows, "Duplicate declaration " + name)
        require(owner in modules and pretty.strip(), "Missing type or owner for " + name)
        rows[name] = {"owner": owner, "type": pretty.strip(), "type_hash": fingerprint,
                      "axioms": axioms(ax)}
    for key in ("DECL", "TYPE", "AXIOMS"):
        require(len(re.findall("^AUDIT_" + key + " ", text, re.M)) == count,
                "Wrong number of AUDIT_" + key + " records")
    require(count == len(rows) > 0, f"Parsed {len(rows)} declarations, expected {count}")
    require(owners == len({row["owner"] for row in rows.values()}), "Owner count mismatch")
    return rows


def check_scopes(standard, full):
    require(STANDARD <= standard.keys(), f"Missing standard declarations: {STANDARD - standard.keys()}")
    require(WINDOW <= full.keys(), f"Missing window declarations: {WINDOW - full.keys()}")
    require(not WINDOW.intersection(standard), "Supplement in standard inventory")
    base = {n: r for n, r in full.items() if r["owner"] != SUPPLEMENT}
    require(base.keys() == standard.keys(), "Unexpected change in declaration coverage")
    for name, row in standard.items():
        for field in ("owner", "type", "type_hash", "axioms"):
            require(row[field] == base[name][field], f"Inconsistent {field} for {name}")


def check_window(text):
    matches = re.findall(r"'([^'\n]+)' depends on axioms: \[([^\]]*)\]", text)
    rows = {name: axioms(ax) for name, ax in matches}
    require(rows.keys() == WINDOW | {BKL_BOUND}, f"Incomplete window check: {sorted(rows)}")
    return rows


def check_index(markdown, standard):
    """Resolve every theorem link against the actual owning module in Lean."""
    rows = {}
    for line in markdown.splitlines():
        if not re.match(r"^\| \d+\.\d+ \|", line):
            continue
        _, number, location, _, links, _ = (cell.strip() for cell in line.split("|"))
        require(number not in rows, "Duplicate paper item " + number)
        declarations = []
        for short, path in re.findall(r"\[`([\w.]+)`\]\((BirkhoffMix/[^)]+\.lean)\)", links):
            name = LIBRARY + "." + short
            owner = ".".join(Path(path).with_suffix("").parts)
            require(name in standard and standard[name]["owner"] == owner,
                    f"{number}: cannot resolve {name} in {owner}")
            declarations.append(name)
        require(declarations and len(declarations) == links.count("]("),
                "Incomplete paper entry " + number)
        rows[number] = {"source": location, "declarations": declarations}
    require(len(rows) == 39, f"Expected 39 paper entries, found {len(rows)}")
    return rows


def check_manuscript(directory, index):
    """Check source positions in the specified edition. The TeX text is optional."""
    chapter, item = 0, 0
    seen = {}
    hashes = {}
    for name in ("body", "intro", "applications", "foundation", "local", "barrier",
                 "entropy", "lattice", "limit", "refs"):
        path = directory / (name + ".tex")
        hashes[path.name] = sha256(path)
        text = path.read_text(encoding="utf-8")
        for line, content in enumerate(text.splitlines(), start=1):
            if content.startswith(r"\chapter{"):
                chapter += 1
                item = 0
            if re.match(r"^\\begin\{(lemma|theorem|corollary|proposition)\}", content):
                item += 1
                seen[f"{chapter}.{item}"] = f"{path.name}:{line}"
    require(seen == {n: row["source"] for n, row in index.items()},
            "Manuscript numbering or source positions differ from THEOREMS.md")
    return hashes


def compare(reference, out):
    baseline = read_json(reference / "report.json")
    require(baseline.get("status") == "passed", "Reference audit has not passed")
    files = ["inputs.json", "revisions.json", "standard.json", "all.json", "window.json", "index.json"]
    if all((d / "manuscript.json").exists() for d in (reference, out)):
        files.append("manuscript.json")
    for file in files:
        prev, curr = read_json(reference / file), read_json(out / file)
        if prev != curr:
            changed = sorted(k for k in prev.keys() | curr.keys() if prev.get(k) != curr.get(k))
            raise ValueError(f"{file}: {len(changed)} differences, including {changed[:10]}")


def new_output(path):
    if path:
        path = path.resolve()
        path.mkdir(parents=True, exist_ok=False)
        return path
    base = ROOT / ".lake/verification"
    base.mkdir(parents=True, exist_ok=True)
    return Path(tempfile.mkdtemp(prefix=datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ-"),
                                 dir=base))


def verify(args, out, report):
    lake = os.environ.get("LAKE") or shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "1")
    # Use only search paths selected by this Lake workspace and toolchain.
    for name in ("LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(name, None)

    def run(label, *command):
        path = out / (label + ".log")
        print(f"[{label}] {path.name}", flush=True)
        start = time.monotonic()
        with path.open("xb") as log:
            result = subprocess.run(command, cwd=ROOT, env=env, stdout=log,
                                    stderr=subprocess.STDOUT)
        report["checks"].append({
            "command": command, "log": path.name, "exit_code": result.returncode,
            "elapsed_seconds": round(time.monotonic() - start, 2),
        })
        require(result.returncode == 0, f"{label} exited with {result.returncode}, see {path}")
        return path.read_text(encoding="utf-8")

    def lean(label, *args):
        return run(label, lake, "env", "lean", *args)

    def save(name, obj):
        with (out / (name + ".json")).open("x", encoding="utf-8") as stream:
            stream.write(json_text(obj))

    def inventory(scope, file, modules):
        rows = parse_inventory(lean(scope, *VERBOSE, str(file)), modules)
        save(scope, rows)
        report[scope] = {
            "declarations": len(rows), "imports": len(modules),
            "owners": len({row["owner"] for row in rows.values()}),
            "axioms": sorted({ax for row in rows.values() for ax in row["axioms"]}),
        }
        print(scope, report[scope], flush=True)
        return rows

    initial = inputs()
    run("tool-tests", sys.executable, "-B", "scripts/test_verify.py")
    save("inputs", initial)
    check_packages(before=True)
    report["lake"] = run("lake-version", lake, "--version").strip()
    lean_log = lean("lean-version", "--version")
    versions = [line for line in lean_log.splitlines() if line.startswith("Lean (version ")]
    require(len(versions) == 1, "Could not identify the Lean toolchain")
    report["lean"] = versions[0]
    version = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    require(f"version {version}," in report["lean"], "Unexpected Lean version")
    run("paths", lake, "env", sys.executable, "-c",
        'import os; print(os.environ["LEAN_PATH"].replace(os.pathsep, "\\n"))')
    run("prepare-kls", lake, "build", "@KlsLean/prepareSources")
    pins, _ = check_packages()
    save("revisions", pins)
    check_compat()
    run("imports", sys.executable, "-B", "scripts/audit_imports.py")
    run("build", lake, "build")
    # Some setup probes use Mathlib modules outside the library dependency closure.
    setup = (ROOT / "SetupChecks.lean").read_text(encoding="utf-8")
    run("setup-build", lake, "build", *header_imports(setup))
    lean("setup", "SetupChecks.lean")
    lean("public-api", "scripts/StandardChecks.lean")
    delmotte = lean("delmotte", "DelmotteChecks.lean")
    summary = re.search(r"^X8_SUMMARY modules=(\d+) declarations=(\d+) private=(\d+) axioms=\[([^\]]*)\]",
                        delmotte, re.M)
    require(summary and all(int(summary[i]) > 0 for i in (1, 2, 3)), "Missing Delmotte audit")
    report["delmotte"] = {"modules": int(summary[1]), "declarations": int(summary[2]),
                          "private": int(summary[3]), "axioms": axioms(summary[4])}
    modules = local_modules()
    standard = inventory("standard", "Audit.lean", set(modules) - {SUPPLEMENT})

    index = check_index((ROOT / "THEOREMS.md").read_text(encoding="utf-8"), standard)
    save("index", index)
    report["paper_entries"] = len(index)
    report["paper_links"] = sum(len(row["declarations"]) for row in index.values())
    if args.manuscript:
        save("manuscript", check_manuscript(args.manuscript, index))

    run("window-build", lake, "build", SUPPLEMENT)
    window = check_window(lean("window", "scripts/WindowChecks.lean"))
    save("window", window)
    run("all-build", lake, "build", *modules)
    all_file = out / "All.lean"
    all_file.write_text("".join(f"import {m}\n" for m in modules) + "\n#audit_birkhoff_public\n",
                        encoding="utf-8")
    full = inventory("all", all_file, set(modules))
    check_scopes(standard, full)
    for name in WINDOW:
        require(full[name]["axioms"] == window[name], "Inconsistent window axioms for " + name)

    if args.replay:
        for target in ("FunctionalInequalities.KLS.BKL.Poincare", "BirkhoffMix.Concavity.KLS",
                       "BirkhoffMix.Canonical", "BirkhoffMix.Passage", "BirkhoffMix.Audit", SUPPLEMENT):
            log = run("replay-" + target, lake, "env", "leanchecker", "-v", target)
            require("replaying " + target in log.splitlines(), "No replay for " + target)
    if args.posterior:
        log = lean("posterior", "scripts/PosteriorVarianceAudit.lean")
        results = re.findall(r"DEPENDENCY_RESULT root=(\S+) forbidden=(\S+) found=(\S+) "
                             r"visited=\d+ unresolved=(\d+)", log)
        edges = {(root, target) for root, target, _, _ in results}
        audit = (ROOT / "scripts/PosteriorVarianceAudit.lean").read_text(encoding="utf-8")
        roots = set(re.findall(r"`(BirkhoffMix\.Localization\.[\w']+)", audit))
        require(roots <= standard.keys(), "Unknown posterior estimate")
        expected = {(r, t) for r in roots for t in ("FunctionalInequalities.KLS.BKL", SUPPLEMENT)}
        require(len(roots) >= 53 and edges == expected and len(results) == len(expected)
                and all(ok == "false" and missing == "0" for _, _, ok, missing in results),
                "Missing or failed posterior dependency checks")
        report["posterior_checks"] = len(results)

    require(initial == inputs(), "Project inputs changed during verification")
    current, other_changes = check_packages()
    require(pins == current, "Dependency revisions changed during verification")
    report["other_package_changes"] = other_changes
    check_compat()
    if args.compare:
        compare(args.compare, out)
        report["compared"] = str(args.compare.resolve())
    report["status"] = "passed"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="new output directory (must not exist)")
    parser.add_argument("--compare", type=Path, help="prior successful verification directory")
    parser.add_argument("--manuscript", type=Path,
                        help="optionally check paper numbering and source lines against a TeX directory")
    parser.add_argument("--posterior", action="store_true",
                        help="also traverse the proof dependencies of the posterior estimates")
    parser.add_argument("--replay", action="store_true",
                        help="replay BKL, KLS, canonical paths, first passage, the aggregate and the supplement")
    args = parser.parse_args()
    try:
        out = new_output(args.output)
    except OSError as error:
        parser.error(str(error))
    free = shutil.disk_usage(ROOT).free
    print(f"Output: {out}\nFree disk space: {free // (1 << 20)} MiB", flush=True)
    report = {"status": "failed", "checks": [], "free_bytes_start": free,
              "started_utc": datetime.now(timezone.utc).isoformat()}
    try:
        verify(args, out, report)
    except (OSError, ValueError, subprocess.CalledProcessError, KeyboardInterrupt) as error:
        report["error"] = str(error) or "Interrupted"
        print(report["error"], file=sys.stderr)
        return 1
    finally:
        report["finished_utc"] = datetime.now(timezone.utc).isoformat()
        report["free_bytes_end"] = shutil.disk_usage(ROOT).free
        (out / "report.json").write_text(json_text(report), encoding="utf-8")
    print(f"Build and axiom checks passed. Report: {out / 'report.json'}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
