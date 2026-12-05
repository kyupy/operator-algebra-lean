#!/bin/sh
set -eu
: "${MATHLIB:?Set MATHLIB to the pinned Mathlib checkout}"
: "${TOOLS:?Set TOOLS to the Lean 4.36.0 and checker bin directory}"
SRC=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
MATHLIB=$(CDPATH= cd -- "$MATHLIB" && pwd)
TOOLS=$(CDPATH= cd -- "$TOOLS" && pwd)
test "$(git -C "$MATHLIB" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
"$TOOLS/lean" --version | grep '4.36.0'
(cd "$SRC" && sha256sum -c SHA256SUMS)
OUT=$(mktemp -d "${TMPDIR:-/tmp}/expectation-stability.XXXXXXXX")
mkdir "$OUT/oleans" "$OUT/logs"
export PATH="$TOOLS:$PATH"
LEAN_PATH="$OUT/oleans:$MATHLIB/.lake/build/lib/lean"
for d in "$MATHLIB"/.lake/packages/*/.lake/build/lib/lean; do
  if [ -d "$d" ]; then LEAN_PATH="$LEAN_PATH:$d"; fi
done
export LEAN_PATH
for mod in DominatedGNSForm VectorStateDistance StateCompression WeakStarUnique CutoffNet CartanStability CartanSharp; do
  lean -M 4096 -j 1 -DwarningAsError=true --root="$SRC" -o "$OUT/oleans/$mod.olean" "$SRC/$mod.lean" > "$OUT/logs/$mod.log" 2>&1
done
cd "$OUT"
cat > Audit.lean <<'LEAN'
import CartanStability
import CartanSharp
#print axioms CartanSharp.dense_unique_extension_stability
#print axioms CartanSharp.positive_unital_sharp_family
LEAN
lean -M 4096 -j 1 -DwarningAsError=true --root="$OUT" -o "$OUT/oleans/Audit.olean" Audit.lean > logs/axioms.log 2>&1
cat logs/axioms.log
grep -Fx "'CartanSharp.dense_unique_extension_stability' depends on axioms: [propext, Classical.choice, Quot.sound]" logs/axioms.log >/dev/null
grep -Fx "'CartanSharp.positive_unital_sharp_family' depends on axioms: [propext, Classical.choice, Quot.sound]" logs/axioms.log >/dev/null
leanexport Audit -- CartanSharp.dense_unique_extension_stability CartanSharp.positive_unital_sharp_family > Cartan.ndjson 2> logs/export.log
sha256sum Cartan.ndjson
cat > nanoda.json <<'JSON'
{"export_file_path":"Cartan.ndjson","use_stdin":false,"permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"num_threads":1,"print_success_message":true,"pp_to_stdout":false}
JSON
nanoda_bin nanoda.json > logs/nanoda.log 2>&1
grep -E '^Checked [0-9]+ declarations with no typechecker errors' logs/nanoda.log
printf 'Replay output: %s\n' "$OUT"
