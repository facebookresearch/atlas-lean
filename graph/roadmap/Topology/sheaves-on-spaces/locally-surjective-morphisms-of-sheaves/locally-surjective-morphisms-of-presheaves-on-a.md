# Locally surjective morphisms of presheaves on a space

Let $\mathcal C$ be a concrete category and $T:F\to G$ a morphism of $\mathcal C$-valued presheaves on a topological space $X$. $T$ is locally surjective when it is locally surjective for the Grothendieck topology of open covers: for every open $U$, every section $t$ of $G$ over $U$ and every $x\in U$, there are an open $V$ with $x\in V\subseteq U$ and a section $s$ of $F$ over $V$ with $T(s)$ equal to the restriction of $t$ to $V$.

## Sources

Source: Mathlib, [`TopCat.Presheaf.IsLocallySurjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/LocallySurjective.lean#L56 "TopCat.Presheaf.IsLocallySurjective").
