# When one pointed cone is a face of another

Let $R$ be a partially ordered semiring with $0\le 1$. Assume that translation preserves its order, as does multiplication on either side by a nonnegative element. Let $M$ be a left $R$-module whose additive structure is an abelian group.

Here a pointed cone contains $0$ and is closed under addition and nonnegative scalar multiplication; it need not be free of lines.

For pointed cones $F$ and $C$ in $M$, to say that $F$ is a **face** of $C$ means that $F\subseteq C$ and that the following test holds: for all $x,y\in C$ and $a\in R$ with $a>0$, if $a x+y\in F$, then $x\in F$.

Source: Mathlib, [`PointedCone.IsFaceOf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Cone/Face/Basic.lean#L49 "PointedCone.IsFaceOf").
