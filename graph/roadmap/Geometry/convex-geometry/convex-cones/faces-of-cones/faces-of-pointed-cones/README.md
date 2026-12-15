# Faces of pointed cones

Let $R$ be a partially ordered semiring with $0\le 1$. Assume that translation preserves its order, as does multiplication on either side by a nonnegative element. Let $M$ be a left $R$-module whose additive structure is an abelian group.

Here a pointed cone contains $0$ and is closed under addition and nonnegative scalar multiplication; it need not be free of lines.

For pointed cones $F$ and $C$ in $M$, to say that $F$ is a **face** of $C$ means that $F\subseteq C$ and that the following test holds: for all $x,y\in C$ and $a\in R$ with $a>0$, if $a x+y\in F$, then $x\in F$.

## Idea

For a finite sum of vectors in the cone, face membership can be checked one summand at a time: the sum belongs precisely when every summand belongs.

Source: Mathlib, [the finite-sum membership criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Cone/Face/Basic.lean#L128 "PointedCone.IsFaceOf.sum_mem_iff_mem").

## Statements

- [When one pointed cone is a face of another](face-condition.md)
- [Which finite sums belong to a face?](finite-sums.md)
- [Cone faces are extreme subsets](extremality.md)
- [Transitivity of the cone face relation](nested-faces.md)
- [Comparing faces of the same cone](comparing-faces.md)

## In Mathlib

- [Membership for a term with positive coefficient in a nonnegative weighted sum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Cone/Face/Basic.lean#L134 "PointedCone.IsFaceOf.mem_of_sum_smul_mem").
