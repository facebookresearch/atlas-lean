# Summability of a nonnegative family by blocks

Let $I,J$ be sets and $f:I\to\mathbb R$ nonnegative. Suppose $(B_j)_{j\in J}$ is a family of subsets of $I$ such that each $i\in I$ lies in exactly one $B_j$. Empty blocks are allowed. Then $(f(i))_{i\in I}$ is summable if and only if both conditions hold:

- For every $j\in J$, the family $(f(i))_{i\in B_j}$ is summable.
- The family of block sums $\bigl(\sum_{i\in B_j} f(i)\bigr)_{j\in J}$ is summable.

Summability here means convergence of the net of finite subsums, ordered by inclusion of finite index sets.

## Sources

- Mathlib, [`summable_partition`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/Real.lean#L78-L81).
