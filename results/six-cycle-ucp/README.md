# Exact UCP approximation on the six-point cycle

Let X = ℤ/6ℤ with geodesic distance d(i,j) = min(|i−j|, 6−|i−j|)/6, using representatives 0 through 5. For unital completely positive maps Φ: C(X) → B and Ψ: B → C(X), the error is the supremum of ‖ΨΦ(f)−f‖∞ over real 1-Lipschitz functions f. The minimum over pairs (Φ,Ψ) is 1/6 for B = ℂ² and 5/36 for B = M₂(ℂ). Both minima are attained. The two lower bounds quantify over arbitrary pairs of unital CP maps, with explicit witnesses given by distance functions.

The theorem concerns one factorization at a time. It does not allow shared randomness between the two maps or optimize over convex combinations of factorizations. This packet formalizes the six-point cycle only, with no result asserted for general cycles or the circle.

## Verified endpoints

- `CycleSix.classical_ucp_lipschitz_lower`
- `CycleSix.classical_ucp_lipschitz_attaining`
- `BlochSix.qubit_cycle_lipschitz_lower`
- `BlochSix.qubit_cycle_attaining`

## Clean native build and independent replay

Run in Bash from this source directory. Set `LEAN_BIN` to the absolute directory containing compatible `lean`, `leanexport`, and `nanoda_bin` executables. Set `MATHLIB` to a prepared checkout at the exact revision below, including the `.lake` build artifacts for Mathlib and its manifest-pinned dependencies. Use Lean 4.36.0 (`lean-toolchain`). `AUDIT.md` identifies the exact x86_64 Linux tools used in the audit. The commands rebuild this packet's source modules in a new directory; they do not rebuild dependencies.

```bash
set -euo pipefail
: "${LEAN_BIN:?set an absolute binary directory}"
: "${MATHLIB:?set an absolute Mathlib source directory}"
input=$(pwd -P)
test "$(git -C "$MATHLIB" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
export PATH="$LEAN_BIN:$PATH"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LEAN_ABORT_ON_PANIC ELAN_TOOLCHAIN
lean --version | tee /dev/stderr | grep -q 'commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
mods=(CycleSix ClassicalUCP BlochSix QubitCycleSix QubitDecoder)
roots=(CycleSix.classical_ucp_lipschitz_lower CycleSix.classical_ucp_lipschitz_attaining
       BlochSix.qubit_cycle_lipschitz_lower BlochSix.qubit_cycle_attaining)
work=$(mktemp -d)
cd "$work"
export LEAN_PATH="$work:$MATHLIB/.lake/build/lib/lean"
for p in "$MATHLIB"/.lake/packages/*/.lake/build/lib/lean; do
  if test -d "$p"; then export LEAN_PATH="$LEAN_PATH:$p"; fi
done
for m in "${mods[@]}"; do
  cp -- "$input/$m.lean" .
  lean -j 1 -M 5000 -DwarningAsError=true -o "$m.olean" "$m.lean"
done
{
  printf 'import QubitCycleSix\nimport QubitDecoder\n'
  printf '#check %s\n' "${roots[@]}"
  printf '#print axioms %s\n' "${roots[@]}"
} > Audit.lean
lean -j 1 -M 5000 -DwarningAsError=true -o Audit.olean Audit.lean | tee axioms.log
for q in "${roots[@]}"; do
  grep -Fx "'$q' depends on axioms: [propext, Classical.choice, Quot.sound]" axioms.log
done
leanexport Audit -- "${roots[@]}" > endpoints.ndjson
test -s endpoints.ndjson
cat > nanoda.json <<'EOF'
{"export_file_path":"endpoints.ndjson","use_stdin":false,"permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"num_threads":1,"print_success_message":true,"pp_to_stdout":false}
EOF
nanoda_bin nanoda.json | tee nanoda.log
grep -E 'Checked [1-9][0-9]* declarations with no typechecker errors' nanoda.log
sha256sum -- *.lean endpoints.ndjson nanoda.json
printf "Replay files: %s\n" "$work"
```

NanoDa may separately report `Unable to print axioms` while the kernel check succeeds; the native check above prints the transitive axioms, and they are audited in the exact export.

## Related work

- Walter D. van Suijlekom, [Gromov–Hausdorff convergence of state spaces for spectral truncations](https://arxiv.org/pdf/2005.08544#page=7), §3.1, Lemma 10, gives a Toeplitz compression/Fejér-kernel construction and a Lipschitz upper bound on the circle.
- Wojciech Rządkowski and Rafał Demkowicz-Dobrzański, [Discrete-to-continuous transition in quantum phase estimation](https://doi.org/10.1103/PhysRevA.96.032319), study covariant and subcovariant measurements in phase estimation, with a prior and a phase-encoding model.
- Péter E. Frenkel and Mihály Weiner, [Classical information storage in an n-level quantum system](https://doi.org/10.1007/s00220-015-2463-0), compare the convex hulls of classical and quantum channel matrices for a single measurement. This is relevant to the shared-randomness distinction, not a claim about the individual nonconvex minimax optima here.
