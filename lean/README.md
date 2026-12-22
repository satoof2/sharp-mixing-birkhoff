# BirkhoffMix

Lean 4 proofs for [*Sharp Mixing Times for Reflected Brownian Motion on the Birkhoff Polytope*](../paper/main.pdf).

[Main theorems](BirkhoffMix/Audit.lean) · [Index by theorem number](THEOREMS.md) · [Examples](scripts/StandardChecks.lean) · [Audit results](AUDIT.md)

## Build and use the library

Run these commands from this directory with Git and [Elan](https://github.com/leanprover/elan) installed. [Setup notes](SETUP.md) cover the pinned packages and the first build.

```sh
lake build
lake env lean scripts/StandardChecks.lean
```

The following example extracts the mixing-time assertion of Theorem 3.1. The two choices of `σ` are `.vertex` and `.worst`.

```lean
module
import BirkhoffMix

open BirkhoffMix Filter
open scoped Topology

example (σ : MixStart) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun k : ℕ => (k : ℝ) * hit (Fσ unitHeatKernel σ k) α)
      atTop (𝓝 (1/2)) :=
  (Audit.continuous σ).2 α hα
```

## Following the proof

* [Continuous mixing](BirkhoffMix/Audit.lean). `Audit.continuous_step` gives the limiting total variation distance at time $c/k$ for $c>0$ and $c\ne 1/2$. At the critical time, [`Audit.vanish`](BirkhoffMix/Canonical.lean) concerns the largest matrix entry. The limiting total variation distance there is open.
* [From tables to the heat kernel](BirkhoffMix/Unique.lean). `Unique.Resolution.Graph.same_graph` identifies the Sobolev graphs for every $k\ge 2$. The proof of [`Audit.profile_sup` and `Audit.crossing`](BirkhoffMix/Audit.lean#L97-L117) uses the resulting kernel limit and [finite graph estimates](BirkhoffMix/Delmotte/Handoff.lean). The latter follow by applying an infinite-graph theorem on the [product with the integer line](BirkhoffMix/Transfer.lean).
* [Discrete mixing](BirkhoffMix/Iterated.lean). `Audit.discrete` takes the limit in the common margin $n$ before the limit in the order $k$. [`Iterated.first_passage` and `Iterated.diagonal_diverges`](BirkhoffMix/Passage.lean) identify the first threshold time and prove divergence after normalization by $k^3$ along $n=k$.
* [Window estimates](BirkhoffMix/Window.lean). `Audit.standard_window` bounds the width by $O_a(\sqrt{\log k}/k^{3/2})$ for fixed $0<a<1/2$. Lean proves the logarithmic input to Lemma 10.3 using the [Bizeul–Klartag–Lehec theorem](KlsLean/README.md). The [supplement](BirkhoffMix/WindowBKL.lean) uses the dimension-free bound directly to obtain $O_a(k^{-3/2})$.

The [index](THEOREMS.md) lists all 39 numbered results, their TeX locations, short descriptions in Japanese and links to the corresponding declarations. The [examples](scripts/StandardChecks.lean) expand the normalizations, quantifiers and order of limits at the point of use.

## Run the checks

From a repository checkout, use Python 3 to compare the Lean declarations with the index and the TeX sources.

```sh
python3 scripts/verify.py --manuscript ../paper
```

The script runs the default build, checks the public statements, builds the supplement separately and audits all local modules. It writes the command logs, declaration inventories and `report.json` to a fresh directory under `.lake/verification/`. To check just the supplement after the default build, run

```sh
lake build BirkhoffMix.WindowBKL
lake env lean scripts/WindowChecks.lean
```

The [audit report](AUDIT.md) describes the permitted axioms, the scope of the checks and the options for kernel replay and comparison across builds.
