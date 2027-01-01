# Simplicial cones

Let $R$ be a partially ordered semiring: $0\leq 1$, addition preserves order, and multiplication on either side by a nonnegative scalar preserves order. Let $M$ be a left $R$-semimodule. A pointed cone is simplicial if it consists of the nonnegative finite combinations of a finite set of vectors that is linearly independent over $R$.

## Idea

The generators must be independent in the ambient semimodule, but they need not span it.

Source: Mathlib, [`PointedCone.IsSimplicial`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Cone/Simplicial.lean#L43 "PointedCone.IsSimplicial").

## Statements

- [A pointed cone with independent generators](independent-conic-generators.md)
- [The cone hull of finitely many independent vectors is simplicial](hull-of-independent-vectors.md)

## Background

- [Pointed convex cones](../pointed-convex-cones/README.md)
