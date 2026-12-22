# FormalPapers / TauCeti compatibility

These two files are derived from FormalPapers revision
`73c76b4ba5589d4214cc55baeacc7d3984d29c86`, under the adjacent Apache-2.0 LICENSE.
The source paths are `PaperLib/Probability/Martingale/ConvexComposition.lean`
and `ContinuousLpDoob.lean`.

Four discrete Doob declarations have the suffix `_birkhoffCompat`, and references
in both files use those names. The continuous-time file imports the local copy.
Apart from these renames and a provenance comment, the source is unchanged.
This avoids collisions with TauCeti's more general, differently parameterized
versions when legacy imports load private transitive proof dependencies.

The source packages and their caches are not patched. `Stochastic.lean` imports
this compatibility copy. The proofs remain kernel-checked; no assumptions or
axioms have been introduced. Both files are included in the all-module audit.
