# Building BirkhoffMix

Use the directory containing [lakefile.toml](lakefile.toml) as your working directory. Git and [Elan](https://github.com/leanprover/elan) are required. The audit scripts use the Python 3 standard library. The first build needs internet access and space for the dependency sources, compiled libraries and intermediate files.

```sh
df -h .
lake build
lake env lean scripts/StandardChecks.lean
```

[lean-toolchain](lean-toolchain) selects Lean 4.36.0. Keep [lake-manifest.json](lake-manifest.json) in place to reproduce the dependency revisions. If memory is limited, set `export LEAN_NUM_THREADS=1` before building. If a source build requires ProofWidgets JavaScript assets, install Node.js and npm, then run `(cd .lake/packages/proofwidgets && lake build widgetJsAll)` and resume the build here.

## Sources

* The manifest fixes [mathlib](https://github.com/leanprover-community/mathlib4), [TauCeti](https://github.com/TauCetiProject/TauCeti), [Formal Papers](https://github.com/google-deepmind/formal-papers) and their transitive dependencies.
* [KlsLean](KlsLean/README.md) fetches a fixed revision of the proof of the Bizeul–Klartag–Lehec theorem and checks the source tree after applying a compatibility patch. Run `lake build @KlsLean/prepareSources` to perform just this step.
* [Compat](BirkhoffMix/Compat/README.md) contains two files derived from Formal Papers. Four declarations have local names to prevent collisions with TauCeti when loading private proofs. The audit checks the files against the pinned upstream sources.

The two adaptations include the [KlsLean license](KlsLean/LICENSE) and [Formal Papers license](BirkhoffMix/Compat/LICENSE).

## Reproducing an audit

Run `python3 scripts/verify.py --manuscript ../paper --replay --posterior` in the repository. For a standalone source archive without the paper, omit `--manuscript ../paper`. Use `--output DIR` to choose a new directory. A second checkout can compare its results with the first by adding `--compare /path/to/DIR`.

After a successful audit, `python3 scripts/pack.py DIR /path/to/lean-birkhoff.tar.gz` packages the verified library, configuration, scripts, documentation and licenses. It checks the audited input hashes and excludes build caches and dependency checkouts. The repository's short `Checks.lean` example is separate from the archive. The archive includes [StandardChecks.lean](scripts/StandardChecks.lean).
