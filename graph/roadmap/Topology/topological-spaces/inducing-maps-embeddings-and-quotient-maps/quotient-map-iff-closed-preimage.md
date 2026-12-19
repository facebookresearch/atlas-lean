# A map is a quotient map iff it is surjective and a set is closed exactly when its preimage is closed

Let $X$ and $Y$ be topological spaces and $q\colon X \to Y$ a function. Then $q$ is a [quotient map](../lattice-of-topologies-and-induced-topologies/quotient-map-topological.md) if and only if $q$ is surjective and, for every subset $C \subseteq Y$, $C$ is closed in $Y$ if and only if $q^{-1}(C)$ is closed in $X$.

## Sources

- Pinned Mathlib: [`Topology.isQuotientMap_iff_isClosed`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Maps/Basic.lean), the closed-preimage characterization.
