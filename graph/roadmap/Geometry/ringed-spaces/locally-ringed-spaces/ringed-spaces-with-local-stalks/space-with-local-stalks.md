# A space with local stalks

Let $X$ be a topological space and $\mathcal{O}_X$ a sheaf of commutative rings with identity on $X$. Thus sections that agree on overlaps glue uniquely over the union. For a point $x$, write $\mathcal{O}_{X,x}$ for the ring of germs of these sections at $x$.

The pair $(X,\mathcal{O}_X)$ is a **locally ringed space** if for every $x\in X$ the ring $\mathcal{O}_{X,x}$ has a unique maximal ideal. The space need not have a point; for the empty space the stalk condition is vacuous.

Source: Mathlib, [`AlgebraicGeometry.LocallyRingedSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/LocallyRingedSpace.lean#L45 "AlgebraicGeometry.LocallyRingedSpace").
