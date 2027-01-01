# Rank under reindexing

Let $R$ be a commutative semiring with identity. Let $u:I\to I'$ and $v:J\to J'$ be bijections, where $J$ and $J'$ are finite. The row sets $I$ and $I'$ need not be finite. Given an $I\times J$ matrix $A$ over $R$, define the $I'\times J'$ matrix $B$ by

$$
B_{i',j'}=A_{u^{-1}(i'),v^{-1}(j')}.
$$

Then $\operatorname{rank} B=\operatorname{rank} A$. Here [rank](rank.md) uses the image of matrix multiplication on column vectors. It is the supremum of the cardinalities of linearly independent subsets of that image if this supremum is finite, and zero otherwise. Empty index sets are allowed. Over the zero semiring this rank convention gives $1$ for every matrix.

## Sources

- Mathlib, [`Matrix.rank_reindex`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Rank.lean#L314 "Matrix.rank_reindex").
- Rank convention for the zero semiring: [`Matrix.rank_subsingleton`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Rank.lean#L137 "Matrix.rank_subsingleton").
