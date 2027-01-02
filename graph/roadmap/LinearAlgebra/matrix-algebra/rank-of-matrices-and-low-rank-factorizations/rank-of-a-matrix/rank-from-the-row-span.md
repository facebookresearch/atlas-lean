# Rank from the row span

Let $K$ be a field and $A$ a matrix over $K$ with finite row and column index
sets $I$ and $J$. The dimension of the image of $x\mapsto Ax$ from $K^J$ to
$K^I$ equals the dimension of the span of the rows:

$$
\operatorname{rank}(A)=\dim_K\operatorname{span}_K\{(A_{ij})_{j\in J}:i\in I\}.
$$

Both sides are zero if either index set is empty.

## Sources

- Mathlib, [`Matrix.rank_eq_finrank_span_row`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Rank.lean#L577-L581).
