# A sharp square-root bound for approximate expectations onto C(X)

Let X be compact Hausdorff and let j:C(X)→A be an injective unital
*-homomorphism into a unital C*-algebra. Assume a dense set of points of X
has the unique state extension property along j. Let E:A→C(X) be a positive
unital map with E j=id. Then any positive unital T:A→C(X) satisfying
‖T j−id‖≤ε, ε≥0, also satisfies ‖T−E‖≤√(2ε).

- `CartanSharp.dense_unique_extension_stability` (`CartanStability.lean`) is
  the abstract theorem, with actual operator norms and actual positive maps.
- `CartanSharp.positive_unital_sharp_family` (`CartanSharp.lean`) gives a
  2×2 example attaining the bound for every ε∈[0,2]. The two diagonal
  characters are separately checked to have unique state extensions.
- `StateCompression.exists_normalized_compression`,
  `VectorStateDistance.norm_vectorFunctional_sub_le`, and
  `CartanSharp.unique_extension_distance_of_net` are reusable components.

This proves the estimate under the stated hypothesis; it does not establish
the hypothesis for a particular groupoid or prove new uniqueness
classification theorems. The symmetric, displacement, and crossed-product
refinements are not part of this formalization.

## Context and provenance

The dense unique-extension hypothesis plus an expectation is called the
canonical almost extension property in G. Nagy and S. Reznikoff,
[*Pseudo-diagonals and uniqueness theorems for crossed products*,
Remark 2.4](https://arxiv.org/pdf/1308.6557#page=4), where it yields
uniqueness. The normalized projection estimate has the same standard
Hilbert-space geometry as the gentle measurement lemma: A. B. Watts and
J. Bostanci, [*Quantum Event Learning and Gentle Random Measurements*,
Lemma 5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol287-itcs2024/LIPIcs.ITCS.2024.97/LIPIcs.ITCS.2024.97.pdf#page=5).
No assertion of novelty or priority is made.

`DominatedGNSForm.lean` is reused without changes from the Apache-2.0
[0–2 expectation gap artifact](https://doi.org/10.5281/zenodo.24856654),
Git blob `2a361f4cd17fff2685235ea41f7277229ade467a` (check the
SHA-256 in `SHA256SUMS` for the actual bytes). No other project modules
are needed.

## Rebuild and check

Use Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`),
a Mathlib checkout at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
with its pinned Lake dependencies and prepared compiled objects, and
the `leanexport` 3.1.0 and `nanoda_bin` 0.4.17 tools.

```sh
# Supply absolute paths to these two directories.
export MATHLIB=/path/to/pinned/mathlib
export TOOLS=/path/to/lean-4.36.0/bin
sh replay.sh
```

The script builds all seven packaged sources into a newly created output
directory, checks exact root axioms, exports those roots, and runs the
independent kernel with a strict allowlist. It does not rebuild Mathlib,
its Lake dependencies, or Lean from source.
