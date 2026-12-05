# Verification record

The seven Lean sources listed in `SHA256SUMS` were compiled into a fresh
directory with warnings treated as errors on Lean 4.36.0 at commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The replay uses prepared
Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and dependencies
pinned by its Lake manifest. It is not a from-source rebuild of Mathlib.

The exact roots were `CartanSharp.dense_unique_extension_stability`
and `CartanSharp.positive_unital_sharp_family`. Both report exactly
`propext`, `Classical.choice`, and `Quot.sound`.

The joint fresh export had SHA-256
`63b8265b761abdbab05f7e3288fc4cc2bd24af5d54371f8b9921545258f76fc6`.
Strict NanoDa 0.4.17 exited zero after checking 54,802 declarations
without typechecker errors. Its separate axiom pretty-printer diagnostic
does not affect the check. Unknown axioms are hard errors.

An independent earlier audit also freshly elaborated the six new modules
against the prebuilt prior GNS dependency and rechecked from compiled
objects. Its separately generated export had SHA-256
`30964f570488e8589161a4c53362e445e8fd26405219c3a2b40b5217b987481b`
and the same 54,802 declarations checked without type errors. Export
bytes depend on the compilation/export layout; the strict recheck above
was run directly on the fresh export. Scope is the statements encoded
in Lean; this is not a mathematical-priority claim.
