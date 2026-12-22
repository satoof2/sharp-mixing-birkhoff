"""Check the source graph. Lean verifies the actual import sets in the full audit."""
import json
import re
from collections import deque
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "BirkhoffMix"
SUPPLEMENT = LIBRARY + ".WindowBKL"
POSTERIOR = [
    LIBRARY + ".Concavity." + name
    for name in (
        "PosteriorVariance", "GaussianChannel", "GaussianDisintegration",
        "ImprovedBochner", "ImprovedLichnerowicz", "GaussianTiltLimit", "ImprovedPosterior",
    )
]


def local_modules():
    return [LIBRARY] + sorted(
        ".".join(p.relative_to(ROOT).with_suffix("").parts)
        for p in (ROOT / LIBRARY).rglob("*.lean")
    )


def header_imports(source):
    """Read Lean header tokens only, skipping line comments and nested block comments."""
    tokens = re.compile(r"\s+|--[^\n]*|/-|(?:[\w'.]+|«[^»]*»)+")
    delimiters = re.compile(r"/-|-/")
    pos = 0
    imported = False
    while pos < len(source):
        match = tokens.match(source, pos)
        if match is None:
            break
        word, pos = match.group(), match.end()
        if word.isspace() or word.startswith("--"):
            continue
        if word == "/-":
            depth = 1
            while depth:
                end = delimiters.search(source, pos)
                if end is None:
                    raise ValueError("Unclosed comment in Lean header")
                depth += 1 if end.group() == "/-" else -1
                pos = end.end()
        elif imported:
            if word != "all":
                yield word
                imported = False
        elif word == "import":
            imported = True
        elif word not in {"module", "prelude", "public", "meta"}:
            break
    if imported:
        raise ValueError("Missing module name in Lean header")


def source_reader():
    kls_config = (ROOT / "KlsLean/lakefile.lean").read_text(encoding="utf-8")
    tree = re.search(r'private def patchedTree := "([0-9a-f]{40})"', kls_config)[1]
    kls = ROOT / "KlsLean/.lake" / tree / "formalization"
    roots = [ROOT, *sorted((ROOT / ".lake/packages").glob("*")), ROOT / "KlsLean",
             kls, kls / "vendor/BrownianMotion", kls / "vendor/LevyStochCalc"]

    @lru_cache(None)
    def candidates(prefix):
        return [r for r in roots if (r / prefix).is_dir() or (r / (prefix + ".lean")).is_file()]

    @lru_cache(None)
    def imports(name):
        for base in candidates(name.split(".")[0]):
            path = base / (name.replace(".", "/") + ".lean")
            if path.is_file():
                return tuple(header_imports(path.read_text(encoding="utf-8")))
        if name == LIBRARY or name.startswith(LIBRARY + "."):
            raise ValueError("Missing local module " + name)
        # Some external modules have no source in Lake's default source directories.
        return ()

    return imports


def path_to(start, predicate, imports):
    queue = deque([(start, [start])])
    seen = {start}
    while queue:
        name, path = queue.popleft()
        if predicate(name):
            return path
        for dep in imports(name):
            if dep not in seen:
                seen.add(dep)
                queue.append((dep, path + [dep]))
    return None


def audit_local(local, imports):
    active, done = set(), set()

    def visit(name):
        if name in active:
            raise ValueError("Import cycle at " + name)
        if name in done:
            return
        active.add(name)
        for dep in imports(name):
            if dep == LIBRARY or dep.startswith(LIBRARY + "."):
                if dep not in local:
                    raise ValueError("Missing local module " + dep)
                visit(dep)
        active.remove(name)
        done.add(name)

    visit(LIBRARY)
    omitted = sorted(local - done)
    if omitted != [SUPPLEMENT]:
        raise ValueError(f"Unexpected standard aggregate omissions: {omitted}")
    for name in sorted(local):
        visit(name)
    print("LOCAL_ACYCLIC", len(done))
    print("STANDARD_OMITTED", json.dumps(omitted))


def main():
    imports = source_reader()
    audit_local(set(local_modules()), imports)

    def bkl(name):
        return "BKL" in name.split(".")

    for start in (LIBRARY, "BirkhoffMix.Main", "BirkhoffMix.Window",
                  "BirkhoffMix.Iterated", "BirkhoffMix.Audit"):
        window = path_to(start, lambda name: name == SUPPLEMENT, imports)
        path = path_to(start, bkl, imports)
        print(json.dumps({"root": start, "WindowBKL": window, "BKL": path}, ensure_ascii=False))
        if window or (start in {"BirkhoffMix.Main", "BirkhoffMix.Window"} and path):
            raise ValueError("Unexpected import in " + start)
    for start in POSTERIOR:
        path = path_to(start, lambda name: bkl(name) or name == SUPPLEMENT, imports)
        print(json.dumps({"root": start, "forbidden_path": path}, ensure_ascii=False))
        if path is not None:
            raise ValueError("Independent posterior estimate imports BKL or WindowBKL")


if __name__ == "__main__":
    main()
