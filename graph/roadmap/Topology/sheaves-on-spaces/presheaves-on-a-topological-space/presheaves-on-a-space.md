# Presheaves on a space

For a category $\mathcal C$ and a topological space $X$, a $\mathcal C$-valued presheaf on $X$ is a contravariant functor from the open sets of $X$, ordered by inclusion, to $\mathcal C$: an object $F(U)$ for each open $U$ and a restriction morphism $F(V)\to F(U)$ whenever $U\subseteq V$, compatible with composition. Presheaves form the functor category.

## Sources

Source: Mathlib, [`TopCat.Presheaf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/Presheaf.lean#L46 "TopCat.Presheaf").
