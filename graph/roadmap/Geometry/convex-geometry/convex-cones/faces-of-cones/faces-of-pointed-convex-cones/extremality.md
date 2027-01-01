# Cone faces are extreme subsets

Let $R$ be a partially ordered semiring with $0\le 1$. Assume that translation preserves its order, as does multiplication on either side by a nonnegative element. Let $M$ be a left $R$-module whose additive structure is an abelian group.

Suppose $F$ is a [face](recognising-one-pointed-cone-as-a-face-of-anothe.md) of a pointed cone $C$ in $M$. Then $F$ is an extreme subset of $C$: it is contained in $C$, and if $x,y\in C$ and the open segment from $x$ to $y$ meets $F$, then $x\in F$. Here the open segment consists of the points $a x+b y$ with $a,b\in R$, $a,b>0$ and $a+b=1$.

Source: Mathlib, [`PointedCone.IsFaceOf.isExtreme`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Cone/Face/Basic.lean#L78 "PointedCone.IsFaceOf.isExtreme").
