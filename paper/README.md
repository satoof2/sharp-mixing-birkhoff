# Sharp Mixing Times for Reflected Brownian Motion on the Birkhoff Polytope

[Read the paper](main.pdf)

Part I presents the mixing problem, the sharp time, comparisons with earlier results and the application to contingency tables. Part II contains the proofs.

The continuous process has generator Δ on matrices with row and column sums one, in the relative Frobenius metric. The discrete walk holds with probability one half and counts rejected proposals. The discrete limit sends the common margin to infinity before the matrix order.

## Building the paper

Run `tectonic main.tex` in this directory. The figures are drawn with TikZ.

## Finite checks

Run `python3 check.py` with Python 3.9 or newer. The script enumerates small fibers and checks connectivity, reversibility, the exit probability at a permutation vertex, the covariance normalization and the segment eigenfunctions. It also checks the first three steps of the product walk used in Chapter 22 by exact integer arithmetic. These computations do not test the large-dimension asymptotics.
