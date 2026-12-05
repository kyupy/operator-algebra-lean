# Operator Algebra Lean Results, Collection 1

Three standalone Lean 4 developments for reuse and verification:

1. [A sharp square-root bound for approximate expectations onto C(X)](results/expectation-stability/README.md). Under dense unique state extension, diagonal defect ε controls the total defect by √(2ε), with a sharp example for every ε in [0,2].
2. [Exact classical and qubit approximation errors on the six-cycle](results/six-cycle-ucp/README.md). A fixed unital completely positive factorization through C² has optimal error 1/6; through M₂ the optimal error is 5/36. Both are attained. This is the six-point result, not the continuum formula.
3. [The exact finite-stage embedding threshold for two stationary matrix systems](results/stationary-af-depth/README.md). A trace-preserving unital *-embedding from the specified source stage n to the target stage N exists exactly when N ≥ 2n. This is a theorem about genuine finite products of matrix C*-algebras; it does not formalize a result about their inductive limits.

Each folder identifies its exact theorem, build inputs, source files, and relevant prior work. Lean 4.36.0 and strict NanoDa check the stated endpoints; see the individual audit records. Repository license: Apache-2.0. No assertions of priority are made.

The archive is part of [Operator Algebras in Lean](https://github.com/kyupy/operator-algebra-lean).
The machine-readable [results.json](results.json) records exact entry points.
These developments used an AI-assisted formalization workflow. The verification
claims above concern the checked Lean statements and their axioms.
