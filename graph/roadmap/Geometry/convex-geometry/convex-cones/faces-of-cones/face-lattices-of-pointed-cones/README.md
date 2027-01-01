# Face lattices of pointed cones

Let $R$ be a partially ordered semiring with $0\le 1$. Assume that translation preserves its order, as does multiplication on either side by a nonnegative element. Let $M$ be a left $R$-module whose additive structure is an abelian group.

Take a pointed cone $C$ in $M$: it contains $0$ and is closed under addition and nonnegative scalar multiplication. Among the faces of $C$, every family has a greatest lower bound and a least upper bound for inclusion. The meet is intersection inside $C$ (so the empty meet is $C$), and the join is the smallest face containing all the given faces.

## Idea

Over a linearly ordered division ring, there is a two-sided test at the bottom of the lattice: a vector $x$ belongs to the least face precisely when the cone contains both $x$ and $-x$.

Source: Mathlib, [the description of the least face](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Cone/Face/Lattice.lean#L129 "PointedCone.Face.lineal_eq_bot").

## Statements

- [Meets and joins of cone faces](complete-lattice.md)
- [The least face is the lineality space](least-face.md)
- [Faces of a product cone](product-cone.md)

## Background

- [Faces of pointed convex cones](../faces-of-pointed-convex-cones/README.md)

## In Mathlib

- [A cone together with the assertion that it is a face of a given cone](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Cone/Face/Lattice.lean#L41 "PointedCone.Face").
