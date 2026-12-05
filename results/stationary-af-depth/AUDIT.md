# Finite-stage verification receipt

Verification target: `StationaryAFDepth.tracePreserving_embedding_iff`.

- Fresh native builds of `StationaryAFDepth.lean` and `StationaryAFFinite.lean`: both exit 0 with warnings treated as errors.
- Separate native import, `#check`, and `#print axioms`: exit 0. Transitive axioms: `propext`, `Classical.choice`, `Quot.sound`.
- Export of the one named theorem and its dependencies: exit 0. Export is 105,784,704 bytes. Separate parsing found the same three axioms and confirmed the named theorem as the last theorem entry.
- Strict independent NanoDa check: exit 0, 19,914 declarations and no typechecker errors; one display diagnostic, `Unable to print axioms`. The strict check treated unpermitted axioms as errors and allowed only the same three axioms.

Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

| Item | SHA-256 |
|---|---|
| `StationaryAFDepth.lean` | `8bf6d56c4260a5e5b89396103ec42132569f44e51be3f9018745865feb4e14fd` |
| `StationaryAFFinite.lean` | `f11605aa28811b401f5cb4580360288fb69e7852daed72b7e292ee4b6f262b51` |
| `lean` | `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00` |
| `leanexport` | `8298d4412a1f8986b5dbfd1d9925211778d8d320fc47b72040c8fdfdd5b603d5` |
| `nanoda_bin` | `8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8` |
| Exact-target NDJSON | `db153ce2baf26afe50799eb7d4deeef2a5e3e1229a7dfa78359f72ad0545d274` |
| Strict NanoDa configuration | `83b600611ad89dfb8c38dbb2bd731f8b40e2875672d11372daec5e3419540792` |

The receipt covers the finite-stage theorem only.
