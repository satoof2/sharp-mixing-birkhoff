# Sharp Mixing Times for Reflected Brownian Motion on the Birkhoff Polytope

[Read the paper (PDF)](paper/main.pdf) · [LaTeX and finite checks](paper/README.md) · [Lean 4 proofs](lean/) · [Theorem index](lean/THEOREMS.md)

The Birkhoff polytope consists of nonnegative square matrices whose rows and columns each sum to one. Starting from a permutation matrix, how long does normally reflected Brownian motion take to approach the uniform distribution?

## Results in the paper

With generator $\Delta$ in the relative Frobenius metric, the mixing time at every fixed total variation threshold $0<\alpha<1$ satisfies

$$
k \tau_k^I(\alpha) \to 1/2, \qquad k \tau_k^*(\alpha) \to 1/2.
$$

Here $k$ is the matrix order, $I$ is the identity matrix and the star denotes the worst starting point. At time $c/k$ the limiting distance is one for $0<c<1/2$ and zero for $c>1/2$. The result leaves the distance at the critical time open.

For integer tables with all margins equal to $n$, the half-lazy walk proposes unit rectangle moves and counts rejected proposals as steps. Its mixing time divided by $kn^2$ tends to $1/2$ **first as $n$ tends to infinity, then as $k$ tends to infinity**. The order matters. Along $n=k$, the same ratio diverges from a permutation vertex and in the worst case.

## Lean 4 proofs

[The main theorems](lean/BirkhoffMix/Audit.lean) are available with a single `import BirkhoffMix`. The names below omit the common prefix `BirkhoffMix.`.

| Paper | Result | Lean declarations |
| --- | --- | --- |
| Theorem 3.1 | Mixing times and the profile away from the critical time | [`Audit.continuous`, `Audit.continuous_step`](lean/BirkhoffMix/Audit.lean#L26-L35) |
| Corollaries 3.2–3.3 | Ratios of mixing times and the window bound | [`Audit.continuous_ratio`, `Audit.standard_window`](lean/BirkhoffMix/Audit.lean#L36-L70) |
| Theorem 7.1 | Uniform convergence over starting points and times, and convergence of threshold times | [`Audit.profile_sup`, `Audit.crossing`](lean/BirkhoffMix/Audit.lean#L97-L117) |
| Theorem 7.2 | Iterated limits for the walk | [`Audit.discrete`](lean/BirkhoffMix/Audit.lean#L118-L121) |
| Proposition 7.3 | Obstruction along $n=k$ | [`obstruction`](lean/BirkhoffMix/Obstruction.lean), [`Iterated.diagonal_diverges`](lean/BirkhoffMix/Passage.lean) |

The discrete proof uses the [Sobolev graph identification](lean/BirkhoffMix/Unique.lean#L2264-L2272) and the [heat-kernel estimates](lean/BirkhoffMix/Delmotte/Handoff.lean) proved in the library. For Lemma 10.3, Lean derives the logarithmic estimate from the stronger [formalized Bizeul–Klartag–Lehec theorem](lean/KlsLean/README.md). The [sharper window bound](lean/BirkhoffMix/WindowBKL.lean) at the end of Chapter 19 is checked separately.

## Reproduce the results

Install Git and [Elan](https://github.com/leanprover/elan). The [toolchain](lean/lean-toolchain) selects Lean 4.36.0. The first build fetches pinned dependencies and needs substantial disk space. From the repository root, run

```sh
cd lean
lake build
lake env lean Checks.lean
```

[Checks.lean](lean/Checks.lean) displays the main statements and their axiom dependencies. For the full audit, run `python3 scripts/verify.py --manuscript ../paper` in `lean/`. This also checks the supplementary window bound and the correspondence between the paper's numbered statements and the [theorem index](lean/THEOREMS.md). See the [build instructions](lean/README.md) and [verification results](lean/AUDIT.md).

To rebuild the PDF and run the finite examples, run `tectonic main.tex` and `python3 check.py` in [paper/](paper/).
