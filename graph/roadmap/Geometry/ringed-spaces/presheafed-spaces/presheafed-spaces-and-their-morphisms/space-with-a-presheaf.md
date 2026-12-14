# A space with a presheaf

Fix a category $C$. A $C$-valued presheafed space is a pair $(X,\mathcal F)$: $X$ is a topological space and $\mathcal F$ is a contravariant functor from its open sets, ordered by inclusion, to $C$. Thus each open $U$, including the empty open, has an object $\mathcal F(U)$. Each inclusion $V\subseteq U$ has a restriction $\mathcal F(U)\to\mathcal F(V)$; restricting to the same open is the identity, and successive restrictions compose. No sheaf axiom is imposed.

Source: Mathlib, [`AlgebraicGeometry.PresheafedSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/PresheafedSpace.lean#L42 "AlgebraicGeometry.PresheafedSpace").
