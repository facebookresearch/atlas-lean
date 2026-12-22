# Cofinality by coverage with lower rays

Let $S$ be a subset of a preordered set $P$. Call $S$ cofinal if for every $x\in P$ some $s\in S$ satisfies $x\le s$. Then $S$ is cofinal exactly when the union, over $s\in S$, of the lower rays $\{x\in P:x\le s\}$ is all of $P$.

## Sources

- Mathlib, [`isCofinal_iff_iUnion_Iic_eq_univ`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Cofinal.lean#L101 "isCofinal_iff_iUnion_Iic_eq_univ").
