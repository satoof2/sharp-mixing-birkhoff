# Sharp Mixing Times for Reflected Brownian Motion on the Birkhoff Polytope

[Read the paper](main.pdf) · [Lean 4 proofs on GitHub](https://github.com/satoof2/sharp-mixing-birkhoff/tree/b90343d272bce37c269add5121ed875161d8bf28/lean)

Part I presents the mixing problem, the sharp time, comparisons with earlier results and the application to contingency tables. Part II contains the proofs.

The continuous process has generator Δ on matrices with row and column sums one, in the relative Frobenius metric. The discrete walk holds with probability one half and counts rejected proposals. The discrete limit sends the common margin to infinity before the matrix order.

## Lean 4 proofs

The chapter *Formal verification in Lean 4* at the end of Part I links Theorems 3.1, 7.1 and 7.2 to the [corresponding Lean declarations](https://github.com/satoof2/sharp-mixing-birkhoff/blob/b90343d272bce37c269add5121ed875161d8bf28/lean/BirkhoffMix/Audit.lean). The [theorem index](https://github.com/satoof2/sharp-mixing-birkhoff/blob/b90343d272bce37c269add5121ed875161d8bf28/lean/THEOREMS.md) covers all 39 numbered results. These links point to the proof revision cited in the PDF.

## Building the paper

Run `tectonic main.tex` in this directory. The figures are drawn with TikZ.

## Finite checks

Run `python3 check.py` with Python 3.9 or newer. The script enumerates small fibers and checks connectivity, reversibility, the exit probability at a permutation vertex, the covariance normalization and the segment eigenfunctions. It also checks the first three steps of the product walk used in Chapter 22 by exact integer arithmetic. These computations do not test the large-dimension asymptotics.
