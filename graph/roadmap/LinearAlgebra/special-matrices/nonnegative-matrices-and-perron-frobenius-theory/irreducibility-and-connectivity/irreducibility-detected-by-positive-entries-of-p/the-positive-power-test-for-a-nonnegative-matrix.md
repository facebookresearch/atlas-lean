# The positive-power test for a nonnegative matrix

Let $A$ be a square matrix indexed by a finite type with decidable equality, over a nontrivial linearly ordered ring with order-compatible ring operations and strictly monotone multiplication on the left by positive scalars. Call $A$ irreducible if its entries are nonnegative and every ordered pair of indices $i,j$ is joined by a path $i=i_0,\ldots,i_m=j$ of positive length $m\geq 1$ with $A_{i_{t-1},i_t}>0$ for each $1\leq t\leq m$. For an entrywise nonnegative $A$, this is equivalent to requiring, for every $i,j$, a positive integer $k$ such that $(A^k)_{ij}>0$.

Source: Mathlib, [`Matrix.isIrreducible_iff_exists_pow_pos`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Irreducible/Defs.lean#L160 "Matrix.isIrreducible_iff_exists_pow_pos").
