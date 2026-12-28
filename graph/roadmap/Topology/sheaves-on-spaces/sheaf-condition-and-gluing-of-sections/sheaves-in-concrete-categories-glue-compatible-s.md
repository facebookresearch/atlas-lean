# Sheaves in concrete categories glue compatible sections uniquely

Let $\mathcal C$ be a concrete category with limits whose forgetful functor reflects isomorphisms and preserves limits. A $\mathcal C$-valued presheaf $F$ on a topological space $X$ is a sheaf if and only if, for every family of opens $U_i$ and every family of sections $s_i\in F(U_i)$ whose restrictions to each $U_i\cap U_j$ agree, there is exactly one section of $F$ over the union of the $U_i$ restricting to every $s_i$.

## Sources

Source: Mathlib, [`TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/SheafCondition/UniqueGluing.lean#L159 "TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing").
