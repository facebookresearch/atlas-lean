# Flatness of a ring map follows from flatness of its local maps at all target primes

Let $f:R\to S$ be a unital homomorphism of commutative rings in the same universe. Suppose that for each prime ideal $Q$ of $S$ the induced local map $R_{f^{-1}(Q)}\to S_Q$ is flat. Then $f$ is flat. Subscripts here mean localization at the indicated prime ideal, inverting the elements outside it; a map is flat when its target is a flat module over its source, so tensoring preserves injections. If $S$ is the zero ring it has no prime ideals and its zero module is flat.

## Sources

- Mathlib, [`RingHom.Flat.ofLocalizationPrime`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RingHom/Flat.lean#L95 "RingHom.Flat.ofLocalizationPrime").
