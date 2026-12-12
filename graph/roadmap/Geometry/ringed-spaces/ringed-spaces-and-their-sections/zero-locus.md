# The zero locus of a family of sections

Let $X$ be a ringed space with structure sheaf $\mathcal O_X$ of commutative rings, the point set of $X$ and the carriers of its section rings lying in the same universe. Let $U$ be open in $X$, and let $S$ be any set of sections of $\mathcal O_X$ over $U$. For $s\in S$, let $D(s)$ be the basic open of $s$: the open set of points $x\in U$ at which the germ $s_x$ of $s$ is invertible in the stalk $\mathcal O_{X,x}$. The zero locus of $S$ in $X$ is the intersection, over $s\in S$, of the complements $X\setminus D(s)$. For $S=\varnothing$ the intersection is all of $X$.

Source: Mathlib, [`AlgebraicGeometry.RingedSpace.zeroLocus`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/Basic.lean#L220 "AlgebraicGeometry.RingedSpace.zeroLocus").
