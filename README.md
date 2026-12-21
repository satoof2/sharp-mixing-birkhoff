# Sharp Mixing Times for Reflected Brownian Motion on the Birkhoff Polytope

[Read the paper (PDF)](paper/main.pdf) · [LaTeX and finite checks](paper/README.md) · [Lean sources](lean/BirkhoffMix) · [Theorem checks](lean/Checks.lean)

The Birkhoff polytope consists of nonnegative square matrices whose rows and columns each sum to one. Starting from a permutation matrix, how long does normally reflected Brownian motion take to approach the uniform distribution?

## Results in the paper

With generator $\Delta$ in the relative Frobenius metric, the mixing time at every fixed total variation threshold $0<\alpha<1$ satisfies

$$
k \tau_k^I(\alpha) \to 1/2, \qquad k \tau_k^*(\alpha) \to 1/2.
$$

Here $k$ is the matrix order, $I$ is the identity matrix and the star denotes the worst starting point. At time $c/k$ the limiting distance is one for $0<c<1/2$ and zero for $c>1/2$. The result leaves the distance at the critical time open.

For integer tables with all margins equal to $n$, the half-lazy walk proposes unit rectangle moves and counts rejected proposals as steps. Its mixing time divided by $kn^2$ tends to $1/2$ **first as $n$ tends to infinity, then as $k$ tends to infinity**. The order matters. Along $n=k$, the same ratio diverges from a permutation vertex and in the worst case.

## Lean 4 status

| Result | Entry point |
| --- | --- |
| Continuous mixing time and cutoff ratios | [Main.lean](lean/BirkhoffMix/Main.lean) provides `mixing_cutoff`. [Concavity/KLS.lean](lean/BirkhoffMix/Concavity/KLS.lean) supplies its Cheeger bound. |
| Window estimates | [Window.lean](lean/BirkhoffMix/Window.lean) gives the logarithmic bound. [WindowBKL.lean](lean/BirkhoffMix/WindowBKL.lean) treats the stronger dimension-free input separately. |
| Heat-kernel estimates for finite graphs | [Transfer.lean](lean/BirkhoffMix/Transfer.lean) passes through a product with the integer line. [Delmotte/Handoff.lean](lean/BirkhoffMix/Delmotte/Handoff.lean) supplies the infinite-graph estimate. |
| Discrete limit | [Iterated.lean](lean/BirkhoffMix/Iterated.lean) combines [profile convergence](lean/BirkhoffMix/Profile.lean) and [threshold convergence](lean/BirkhoffMix/Crossing.lean). The Sobolev identification below remains an explicit hypothesis. |
| Diagonal obstruction and the two-by-two case | [Obstruction.lean](lean/BirkhoffMix/Obstruction.lean), [SegmentFinite.lean](lean/BirkhoffMix/SegmentFinite.lean), [SegmentHeat.lean](lean/BirkhoffMix/SegmentHeat.lean) |

**Remaining hypothesis.** The Lean proof of the iterated limit uses `Unique.Resolution.sameGraph k` for every $k \ge 2$. This equates the closure of the test-function graph used for the lattice limit with the graph defining the Neumann form. See [Unique.lean](lean/BirkhoffMix/Unique.lean) for the definition and [Checks.lean](lean/Checks.lean) for the exact conditional statement. A successful build alone does not discharge this hypothesis.

## Reproduce the checks

Run the finite examples with Python 3.9 or newer:

```sh
python3 paper/check.py
```

For the Lean development, install Git and [Elan](https://github.com/leanprover/elan). From the repository root:

```sh
cd lean
lake exe cache get
lake build
lake build BirkhoffMix.Concavity.KLS BirkhoffMix.WindowBKL BirkhoffMix.Delmotte.WideExample BirkhoffMix.Delmotte.OffDiagonal
lake env lean Checks.lean
```

The [toolchain](lean/lean-toolchain) pins Lean 4.36.0. The [Lake manifest](lean/lake-manifest.json) fixes mathlib, [TauCeti](https://github.com/TauCetiProject/TauCeti), [Formal Papers](https://github.com/google-deepmind/formal-papers) and their dependencies. The [KLS adapter](lean/KlsLean/README.md) fetches a pinned revision of [kls-lean](https://github.com/human-ai-mathematics/kls-lean) and applies a compatibility patch. The first build requires network access, substantial disk space and time to compile the dependencies.

The default target imports the paper's main modules. The KLS adapter and the stronger window estimate are separate targets. The check file displays selected theorem types and axiom dependencies. It does not perform a project-wide audit.

To rebuild the paper, run `cd paper && tectonic main.tex`.
