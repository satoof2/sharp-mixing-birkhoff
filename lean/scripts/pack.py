"""Package verified sources without Git metadata, dependency checkouts or build caches."""
import argparse
import gzip
import hashlib
from io import BytesIO
from pathlib import Path
import tarfile

from verify import ROOT, inputs, read_json, require

DOCUMENTS = {
    ".gitignore", "README.md", "SETUP.md", "AUDIT.md",
    "KlsLean/.gitignore", "KlsLean/LICENSE", "KlsLean/README.md",
    "BirkhoffMix/Compat/LICENSE", "BirkhoffMix/Compat/README.md",
}


def archive(verification):
    report = read_json(verification / "report.json")
    require(report.get("status") == "passed", "Expected a successful verification")
    checked = read_json(verification / "inputs.json")
    require(checked == inputs(), "Inputs changed since verification")
    buffer = BytesIO()
    with gzip.GzipFile(fileobj=buffer, mode="wb", mtime=0) as compressed:
        with tarfile.open(fileobj=compressed, mode="w") as tar:
            for name in sorted(checked.keys() | DOCUMENTS):
                path = ROOT / name
                require(path.resolve() == path, "Unexpected symlink: " + name)
                data = path.read_bytes()
                if name in checked:
                    require(hashlib.sha256(data).hexdigest() == checked[name], "Changed: " + name)
                item = tarfile.TarInfo("lean-birkhoff/" + name)
                item.size = len(data)
                item.mode = 0o644
                tar.addfile(item, BytesIO(data))
    return buffer.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("verification", type=Path, help="output directory from verify.py")
    parser.add_argument("output", type=Path, help="new .tar.gz file")
    args = parser.parse_args()
    try:
        data = archive(args.verification)
        with args.output.open("xb") as dest:
            dest.write(data)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    print(hashlib.sha256(data).hexdigest(), args.output)


if __name__ == "__main__":
    main()
