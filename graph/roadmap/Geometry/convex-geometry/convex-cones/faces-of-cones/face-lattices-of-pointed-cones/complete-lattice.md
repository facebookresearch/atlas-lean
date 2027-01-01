# Meets and joins of cone faces

Let $R$ be a partially ordered semiring with $0\le 1$. Assume that translation preserves its order, as does multiplication on either side by a nonnegative element. Let $M$ be a left $R$-module whose additive structure is an abelian group.

Let $C$ be a pointed cone in $M$, that is, a subset containing $0$ and closed under addition and nonnegative scalar multiplication. Its [faces](../faces-of-pointed-convex-cones/recognising-one-pointed-cone-as-a-face-of-anothe.md), ordered by inclusion, form a complete lattice. For every family of faces, its meet consists of the points of $C$ belonging to every face in the family; its join is the least face containing every member of the family. This includes the empty family, whose meet is $C$.

Source: Mathlib, [`PointedCone.Face.instCompleteLattice`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Cone/Face/Lattice.lean#L109 "PointedCone.Face.instCompleteLattice").
