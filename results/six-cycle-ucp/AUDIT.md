# Six-point cycle verification receipt

Scope: the four lower/attaining UCP endpoints listed in `README.md`, for the six-point cycle only. All five source modules were freshly built with warnings treated as errors against prepared pinned dependencies. A separate fresh import checked the four complete statements and printed each endpoint's transitive axioms. Both the native axiom check and a stream inspection of the exact export found only `propext`, `Classical.choice`, and `Quot.sound`.

Lean, the root-only exporter, and the strict independent NanoDa replay all exited 0. The joint export is 390,006,896 bytes and contains all four exact theorem records with proofs. NanoDa checked 56,715 declarations, with zero typechecker errors. Its separate `Unable to print axioms` diagnostic concerns rendering; the strict configuration rejects unpermitted axioms.

Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (x86_64 Linux).

| File or audit artifact | SHA-256 |
|---|---|
| `BlochSix.lean` | `d792195149dce32b1f8aec6e42186afc24b4443443e530ce8362fb85318e550f` |
| `ClassicalUCP.lean` | `a98327d8c9f2e92b7d2ced5550b67777a358732fa1cfc918d29cd6dcb1b3154a` |
| `CycleSix.lean` | `4e0ff3abfebffcb96cdde9c9f1c0c887742df915dd710cb07d415b7991ac37f0` |
| `QubitCycleSix.lean` | `81feca705c20686fcd12d820949eb8a32a730ab1d92aadbd114345a26552e298` |
| `QubitDecoder.lean` | `a9d8bb61671085da2effb975ea3cafde874da0e5480e55c3b2c9fdd12e2e1ca3` |
| `lean` | `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00` |
| `leanexport` | `8298d4412a1f8986b5dbfd1d9925211778d8d320fc47b72040c8fdfdd5b603d5` |
| `nanoda_bin` | `8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8` |
| Joint root export | `4af2aee6f3a7a21ce0a8d4f76580499792dc0c5c25c313eaa4e134f12f1b024d` |
| Strict NanoDa configuration | `c46d3ba3ad94f0fcc9e87d0ae92751cf4300769a3ceb34215a553f92a817a78b` |

This source packet vendors no dependency files or tool binaries. See the enclosing release for project license terms; dependencies retain their upstream terms.
