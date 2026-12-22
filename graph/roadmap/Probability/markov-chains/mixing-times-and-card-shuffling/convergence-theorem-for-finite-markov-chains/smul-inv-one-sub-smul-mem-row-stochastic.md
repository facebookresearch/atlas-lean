# The Abel resolvent of a stochastic matrix is stochastic

If `P` is row-stochastic and
`0 < u ≤ 1`, the matrix `u • (1 - (1 - u) • P)⁻¹` is row-stochastic: its entries are nonnegative
and its rows sum to `1`.

## Sources

- derived here. The entries of `M = (1 - (1 - u) • P)⁻¹` satisfy `M i j = 1 i j + (1 - u) ∑ₖ P i k M k j`; if column `j` of `M` is smallest at row `i₀`, this forces `u M i₀ j ≥ 0`, so the column is nonnegative. The row sums follow from `(1 - (1 - u) • P) *ᵥ 1 = u • 1`. `Matrix.inv_one_sub_nonneg` proves the nonnegativity of `(1 - K)⁻¹` for an entrywise nonnegative `K` of spectral radius below `1`.
