# Flatness of a ring map follows from flatness of its local maps at all target primes

Let $f:R\to S$ be a unital homomorphism of commutative rings in the same universe. Suppose that for each prime ideal $Q$ of $S$ the induced local map $R_{f^{-1}(Q)}\to S_Q$ is flat. Then $f$ is flat. Subscripts here mean localization at the indicated prime ideal, inverting the elements outside it; a map is flat when its target is a flat module over its source, so tensoring preserves injections. If $S$ is the zero ring it has no prime ideals and its zero module is flat.

## Idea

Each target prime selects its own source prime by contraction. The test does not ask for unrelated localizations of the two rings. It works because flatness of $S$ over $R$ can be tested after localizing $S$ at each maximal ideal $Q$, and $S_Q$ is flat over $R$ as the composite of the flat localization $R\to R_{f^{-1}(Q)}$ with the local map.

## Statements

- [Flatness of a ring map follows from flatness of its local maps at all target primes (`RingHom.Flat.ofLocalizationPrime`)](flatness-of-a-ring-map-follows-from-flatness-of.md).
