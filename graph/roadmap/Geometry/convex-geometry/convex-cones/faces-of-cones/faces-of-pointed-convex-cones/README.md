# Faces of pointed convex cones

Let $R$ be a partially ordered semiring in which $0\le 1$, addition is order preserving, and multiplication on either side by a nonnegative scalar is order preserving and $M$ a left $R$-module with additive group. For pointed cones $F,C$ in $M$ (submodules over the nonnegative scalars), $F$ is a face of $C$ if $F\subseteq C$ and the following implication holds: whenever $x,y\in C$, $a>0$ in $R$, and $ax+y\in F$, one has $x\in F$.

## Idea

For example, in the nonnegative real quadrant the horizontal axis inside the quadrant is a face. If a positive multiple of one vector plus another has second coordinate zero, the first vector already had second coordinate zero.

For a finite sum of vectors in the cone, face membership can be checked one summand at a time: the sum belongs precisely when every summand belongs.

Source: Mathlib, [the finite-sum membership criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Cone/Face/Basic.lean#L128 "PointedCone.IsFaceOf.sum_mem_iff_mem").

## Statements

- [Recognising one pointed cone as a face of another (`PointedCone.IsFaceOf`)](recognising-one-pointed-cone-as-a-face-of-anothe.md)
- [Which finite sums belong to a face? (`PointedCone.IsFaceOf.sum_mem_iff_mem`)](finite-sums.md)
- [Cone faces are extreme subsets (`PointedCone.IsFaceOf.isExtreme`)](extremality.md)
- [Transitivity of the cone face relation (`PointedCone.IsFaceOf.trans`)](nested-faces.md)
- [Comparing faces of the same cone (`PointedCone.IsFaceOf.isFaceOf_iff_le`)](comparing-faces.md)

## In Mathlib

- [Bundling a pointed cone with its face condition gives an element of the face lattice](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Cone/Face/Lattice.lean#L41 "PointedCone.Face")
- [Membership for a term with positive coefficient in a nonnegative weighted sum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Cone/Face/Basic.lean#L134 "PointedCone.IsFaceOf.mem_of_sum_smul_mem")
