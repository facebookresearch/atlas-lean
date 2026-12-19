# The matrix of a stochastic matrix is row-stochastic

For a stochastic matrix $P$ on the
states $\{0, \dots, M\}$, the underlying matrix `P.toMatrix` has nonnegative entries and rows
summing to $1$: `P.toMatrix ∈ Matrix.rowStochastic ℝ (Fin (M + 1))`.

## Sources

- derived here, from the fields `StochasticMatrix.nonneg` and `StochasticMatrix.row_sum`.
