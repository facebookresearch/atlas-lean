# Irreducibility detected by positive entries of powers

Let $A$ be a square matrix indexed by a finite type with decidable equality, over a nontrivial linearly ordered ring with order-compatible ring operations and strictly monotone multiplication on the left by positive scalars. Call $A$ irreducible if its entries are nonnegative and every ordered pair of indices $i,j$ is joined by a path $i=i_0,\ldots,i_m=j$ of positive length $m\geq 1$ with $A_{i_{t-1},i_t}>0$ for each $1\leq t\leq m$. For an entrywise nonnegative $A$, this is equivalent to requiring, for every $i,j$, a positive integer $k$ such that $(A^k)_{ij}>0$.

## Idea

A positive entry of a power witnesses a walk through positive entries. The required length can vary with the endpoints; one common exponent is not required.

## Statements

- [The positive-power test for a nonnegative matrix](the-positive-power-test-for-a-nonnegative-matrix.md) (`Matrix.isIrreducible_iff_exists_pow_pos`)
