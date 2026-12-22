# Functions satisfying a local predicate form a sheaf

Let $X$ be a topological space and $T$ a family of types indexed by the points of $X$. A local predicate assigns to each open $U$ a condition on functions $f$ with $f(x)\in T(x)$ for $x\in U$; it must be stable under restriction to smaller opens, and a function must satisfy it on $U$ as soon as every point of $U$ has an open neighbourhood inside $U$ on which the restriction satisfies it. For a local predicate $P$, the presheaf of types sending $U$ to the functions on $U$ satisfying $P$ is a sheaf.

## Sources

Source: Mathlib, [`TopCat.subpresheafToTypes.isSheaf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/LocalPredicate.lean#L244 "TopCat.subpresheafToTypes.isSheaf").
