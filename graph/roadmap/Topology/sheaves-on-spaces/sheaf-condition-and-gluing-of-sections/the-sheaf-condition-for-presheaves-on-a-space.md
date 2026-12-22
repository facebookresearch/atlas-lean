# The sheaf condition for presheaves on a space

Let $\mathcal C$ be a category and $F$ a $\mathcal C$-valued presheaf on a topological space $X$. $F$ is a sheaf when it is a sheaf for the Grothendieck topology of open covers on the open sets of $X$: for every object $A$ of $\mathcal C$, every open $U$ and every open cover of $U$, each family of maps from $A$ to the values of $F$ on the members of the cover that agree after restriction to smaller opens comes from exactly one map from $A$ to $F(U)$. Here the open sets of $X$, ordered by inclusion, carry the Grothendieck topology in which a family of open subsets of $U$ covers $U$ when every point of $U$ lies in one of them.

## Sources

Source: Mathlib, [`TopCat.Presheaf.IsSheaf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/Sheaf.lean#L83 "TopCat.Presheaf.IsSheaf").
