# Restriction along an open embedding

Let $j:U\to X$ be a homeomorphism from a topological space $U$ onto an open subspace of a locally ringed space $X$. The restriction of $X$ along $j$ has space $U$ and assigns to each open $V\subseteq U$ the ring $\mathcal{O}_X(j(V))$, with the restrictions of $\mathcal{O}_X$. This is again a locally ringed space.

## Idea

The embedding lets us read any open neighbourhood in $U$ as an open neighbourhood in $X$. This is why the restriction keeps the same germs at corresponding points.

## Statements

- [Restricting the structure sheaf](restricted-space.md)
- [Stalks after open restriction](stalk-of-restriction.md)
- [Restriction to the whole space](restriction-to-whole-space.md)

## Background

- [Ringed spaces with local stalks](../ringed-spaces-with-local-stalks/README.md)

## In Mathlib

- [The morphism from the restriction to the original space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/LocallyRingedSpace.lean#L259 "AlgebraicGeometry.LocallyRingedSpace.ofRestrict")
