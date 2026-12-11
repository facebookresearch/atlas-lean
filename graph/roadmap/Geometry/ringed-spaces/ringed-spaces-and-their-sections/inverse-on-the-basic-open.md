# A section is invertible on its basic open

Take the point set of $X$ and the carriers of its section rings in the same universe. Let $s$ be a section over an open subset $U$ of a ringed space $X$. Put $D(s)=\{x\in U:s_x\text{ is invertible in }\mathcal O_{X,x}\}$, where $s_x$ is the germ of $s$ at $x$. Then the restriction of $s$ to $D(s)$ is a unit of $\mathcal O_X(D(s))$.

Source: Mathlib, [`AlgebraicGeometry.RingedSpace.isUnit_res_basicOpen`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/Basic.lean#L161 "AlgebraicGeometry.RingedSpace.isUnit_res_basicOpen").
