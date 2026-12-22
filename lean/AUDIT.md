# Verification of BirkhoffMix

The library was checked on 22 December 2026 with Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). See the [build instructions](SETUP.md) and the [index of numbered results](THEOREMS.md).

## Results

| Check | Modules loaded | Modules declaring constants | Declarations |
| --- | ---: | ---: | ---: |
| [Standard import](Audit.lean) | 120 | 119 | 6,550 |
| All local modules, including [the supplementary bound](BirkhoffMix/WindowBKL.lean) | 121 | 120 | 6,600 |

The inventories cover the local `BirkhoffMix` modules. They include private proofs, definitions and generated declarations. For each declaration the audit uses `Lean.collectAxioms` to inspect transitive dependencies, including dependencies in external packages. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. No declaration depended on `sorryAx` or any other axiom outside this set.

The full inventory contains 99 declarations using no axioms, 643 using only `propext`, 305 using `propext` and `Quot.sound`, and 5,553 using all three. The standard import and the full inventory agree on every shared declaration's type and axioms.

The [public examples](scripts/StandardChecks.lean) check the normalizations, quantifiers and order of limits through `import BirkhoffMix`. The [Delmotte audit](DelmotteChecks.lean) checks 1,020 declarations across 40 modules. The [supplementary examples](scripts/WindowChecks.lean) check the sharper window estimate and the underlying Bizeul–Klartag–Lehec theorem.

The [verification script](scripts/verify.py) also resolves 62 declaration links for the paper's three theorems, two corollaries, nine propositions and 25 lemmas. With `--manuscript ../paper` it checks their numbers and TeX source positions. The index gives readers a way to compare each mathematical statement with its formal type. The script checks locations and declaration ownership. Interpreting the prose still requires reading the statements.

## Proof dependencies

For Lemma 10.3, [the Lean proof](BirkhoffMix/Concavity/KLS.lean) derives the logarithmic estimate from the dimension-free Poincaré theorem of Bizeul, Klartag and Lehec (BKL). The [KlsLean package](KlsLean/README.md) builds that theorem from source. The continuous cutoff, standard window estimate and discrete mixing theorem all use this proof. The separate module `BirkhoffMix.WindowBKL` gives the improved rate from the end of Chapter 19.

[DependencyAudit.lean](scripts/DependencyAudit.lean) tests a stronger independence condition. It reports a path to BKL for each of its four roots and exits with code 1. None of these roots reaches `BirkhoffMix.WindowBKL`. The standard audit checks the axioms used by the BKL proof. The optional [posterior variance check](scripts/PosteriorVarianceAudit.lean) separately verifies that its 53 estimates are independent of both BKL and the supplementary module.

## Reproducibility

```sh
python3 scripts/verify.py --manuscript ../paper --replay --posterior
```

The `--replay` option uses `leanchecker` on six modules, each with its imports loaded. They cover the BKL Poincaré theorem, the Cheeger estimate, the reflected process, first passage times, the main statements and the sharper window estimate.

The audit was also run after rebuilding the library from source in a separate directory with previously built dependencies. The 140 input hashes, pinned revisions, standard and full inventories, supplementary axiom lists and theorem index agreed across builds. Each run records the results in `report.json` and the inventories in `standard.json` and `all.json`. The [setup notes](SETUP.md) describe how to compare two runs.
