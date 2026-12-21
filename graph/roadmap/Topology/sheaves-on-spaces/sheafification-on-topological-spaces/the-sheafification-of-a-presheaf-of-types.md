# The sheafification of a presheaf of types

For a presheaf of types $F$ on a topological space $X$, its sheafification is the sheaf whose sections over an open $U$ are the functions $f$ assigning to each $x\in U$ an element of the stalk $F_x$ such that every point of $U$ has an open neighbourhood $V$ in $U$ and a section $g$ of $F$ over $V$ with $f(y)$ the germ of $g$ at $y$ for all $y\in V$.

## Sources

Source: Mathlib, [`TopCat.Presheaf.sheafify`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/Sheafify.lean#L68 "TopCat.Presheaf.sheafify").
