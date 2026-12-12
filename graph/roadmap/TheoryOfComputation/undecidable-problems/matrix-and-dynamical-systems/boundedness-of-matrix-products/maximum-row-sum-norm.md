# Maximum row-sum seminorm of a matrix

Let $A=(a_{ij})$ have finite row and column index sets $I$ and $J$, with entries in a seminormed additive commutative group. For the matrix seminorm that takes the supremum of the row $\ell^1$ seminorms,

$$
\|A\|=\sup_{i\in I}\sum_{j\in J}\|a_{ij}\|.
$$

The supremum is taken in the nonnegative reals, so it is zero for an empty row index set. Each row sum is zero if the column index set is empty.

## Sources

- Mathlib, [the maximum row-sum formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Matrix/Normed.lean#L311 "Matrix.linfty_opNorm_def").
