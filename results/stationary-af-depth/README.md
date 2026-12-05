# Exact depth for a finite-stage trace-preserving embedding

For integers n ≥ 1 and N ≥ 0, define A(n) and B(N) as direct sums of two complex matrix algebras. The source block sizes are (5ⁿ − 1)/2 and (5ⁿ + 1)/2; the target block sizes are (5ᴺ − 1)/4 and (3·5ᴺ + 1)/4. At stage k, the trace is the sum of the two ordinary matrix traces divided by 5ᵏ.

`StationaryAFDepth.tracePreserving_embedding_iff` proves that an injective unital complex *-algebra map A(n) → B(N) preserving these traces exists exactly when 2n ≤ N. The necessity proof extracts nonnegative integer multiplicities; the sufficiency proof constructs block-diagonal maps. The theorem concerns these individual finite-stage algebras. It does not prove compatibility of maps across stages, a telescoping statement, or any embedding or obstruction for AF inductive limits.

## Clean build and strict replay

Run in Bash from this source directory with two prerequisites: `LEAN_BIN` is the absolute directory containing the compatible executables `lean`, `leanexport`, and `nanoda_bin`; `MATHLIB` is the absolute directory of a prepared Mathlib checkout at the stated commit, with its manifests' dependency build artifacts in `.lake`. The `lean-toolchain` pins Lean 4.36.0. The audit below was run on x86_64 Linux with the binaries identified in `AUDIT.md`. Provisioning Mathlib and its artifacts is a separate prerequisite.

```bash
set -euo pipefail
: "${LEAN_BIN:?set an absolute binary directory}"
: "${MATHLIB:?set an absolute Mathlib source directory}"
input=$(pwd -P)
test "$(git -C "$MATHLIB" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
export PATH="$LEAN_BIN:$PATH"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LEAN_ABORT_ON_PANIC ELAN_TOOLCHAIN
lean --version
test -f "$MATHLIB/.lake/build/lib/lean/Mathlib/Analysis/CStarAlgebra/CStarMatrix.olean"
work=$(mktemp -d)
cp -- "$input/StationaryAFDepth.lean" "$input/StationaryAFFinite.lean" "$work/"
cd "$work"
export LEAN_PATH="$work:$MATHLIB/.lake/build/lib/lean"
for p in "$MATHLIB"/.lake/packages/*/.lake/build/lib/lean; do
  if test -d "$p"; then export LEAN_PATH="$LEAN_PATH:$p"; fi
done
lean -j 1 -M 5000 -DwarningAsError=true -o StationaryAFDepth.olean StationaryAFDepth.lean
lean -j 1 -M 5000 -DwarningAsError=true -o StationaryAFFinite.olean StationaryAFFinite.lean
cat > Audit.lean <<'EOF'
import StationaryAFFinite
#check StationaryAFDepth.tracePreserving_embedding_iff
#print axioms StationaryAFDepth.tracePreserving_embedding_iff
EOF
lean -j 1 -M 5000 -DwarningAsError=true Audit.lean | tee axioms.log
grep -Fx "'StationaryAFDepth.tracePreserving_embedding_iff' depends on axioms: [propext, Classical.choice, Quot.sound]" axioms.log
leanexport StationaryAFFinite -- StationaryAFDepth.tracePreserving_embedding_iff > theorem.ndjson
test -s theorem.ndjson
cat > nanoda.json <<'EOF'
{"export_file_path":"theorem.ndjson","use_stdin":false,"permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"num_threads":1,"print_success_message":true,"pp_to_stdout":false}
EOF
nanoda_bin nanoda.json | tee nanoda.log
grep -E 'Checked [1-9][0-9]* declarations with no typechecker errors' nanoda.log
sha256sum StationaryAFDepth.lean StationaryAFFinite.lean theorem.ndjson nanoda.json
printf "Replay files: %s\n" "$work"
```

This rebuilds both submitted modules from source against the prepared pinned dependency artifacts. It does not rebuild Mathlib or its dependencies. The export contains only the named theorem and its dependency closure. A successful NanoDa run may report a separate axiom pretty-printer diagnostic; use the native axiom check above for the printed list.

## Classical background

- M. Amini, G. A. Elliott, and N. Golestani, [The category of Bratteli diagrams](https://doi.org/10.4153/CJM-2015-001-8), *Canad. J. Math.* 67(5) (2015), 990–1023, Theorem 2.1, for the multiplicity matrices of homomorphisms of finite-dimensional C*-algebras.
- D. Handelman, [Positive matrices and dimension groups affiliated to C*-algebras and topological Markov chains](https://www.theta.ro/jot/archive/1981-006-001/1981-006-001-006.html), *J. Operator Theory* 6(1) (1981), 55–74, for the stationary positive-matrix and dimension-group setting.
