# A section is invertible on its basic open

Let $X$ be a ringed space with structure sheaf $\mathcal O_X$ of commutative rings, whose point set lies in the same universe as the carriers of its section rings, let $U$ be an open subset of $X$, and let $s\in\mathcal O_X(U)$ be a section over $U$. Let $D(s)$ be the open set $\{x\in U:s_x\text{ is invertible in the stalk }\mathcal O_{X,x}\}$, where $s_x$ is the germ of $s$ at $x$. Then the restriction of $s$ to $D(s)$ is a unit of $\mathcal O_X(D(s))$.

Source: Mathlib, [`AlgebraicGeometry.RingedSpace.isUnit_res_basicOpen`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/Basic.lean#L161 "AlgebraicGeometry.RingedSpace.isUnit_res_basicOpen").
