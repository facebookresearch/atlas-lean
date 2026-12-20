# Faces of pointed convex cones

Let $R$ be a partially ordered semiring in which $0\le 1$, addition is order preserving, and multiplication on either side by a nonnegative scalar is order preserving and $M$ a left $R$-module with additive group. For pointed cones $F,C$ in $M$ (submodules over the nonnegative scalars), $F$ is a face of $C$ if $F\subseteq C$ and the following implication holds: whenever $x,y\in C$, $a>0$ in $R$, and $ax+y\in F$, one has $x\in F$.

## Idea

For example, in the nonnegative real quadrant the horizontal axis inside the quadrant is a face. If a positive multiple of one vector plus another has second coordinate zero, the first vector already had second coordinate zero.

## Statements

- [Recognising one pointed cone as a face of another (`PointedCone.IsFaceOf`)](recognising-one-pointed-cone-as-a-face-of-anothe.md)

## In Mathlib

- [Bundling a pointed cone with its face condition gives an element of the face lattice](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Cone/Face/Lattice.lean#L41 "PointedCone.Face")
