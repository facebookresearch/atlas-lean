# Sheaf of smooth maps

Let $M$ and $N$ be topological spaces in the same universe with charts and models with corners in normed vector spaces over the same nontrivially normed field $k$. There is a sheaf of sets on $M$ whose sections on an open set $U$ are the smooth maps $U\to N$, with restriction given by restriction of functions. Smoothness is measured in the given charts and models.

## Idea

A section has one value at each point. When sections agree on overlaps, these values specify the glued map; smoothness can be checked on the pieces.

## Statements

- [Smooth maps into a charted space form a sheaf](sheaf-with-values-in-a-charted-space.md)
- [Pullback of smooth sections by a smooth map](pullback-of-smooth-sections.md)
- [Smooth ring-valued functions form a sheaf of commutative rings](sheaf-of-ring-valued-functions.md)

## Background

- [Sheaves from local conditions in charts](../sheaves-from-local-conditions-in-charts/README.md)

## In Mathlib

- [Sheaf of groups for maps into a Lie group](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Sheaf/Smooth.lean#L196 "smoothSheafGroup").
- [Sheaf of commutative groups for maps into an abelian Lie group](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Sheaf/Smooth.lean#L227 "smoothSheafCommGroup").
- [Sheaf of rings for maps into a smooth ring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Sheaf/Smooth.lean#L267 "smoothSheafRing").
