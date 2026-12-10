# Eigenvalues in decreasing order

For a real symmetric `m × m` matrix `S` and
`1 ≤ i ≤ m`, `sortedEigenvalue S i = λ_i(S)`, the `i`-th largest eigenvalue of `S` counted with
multiplicity (`Matrix.IsHermitian.eigenvalues₀`, which lists the eigenvalues in decreasing
order). It is `0` for `i = 0`, for `i > m` and for a matrix that is not symmetric. So
`τ ≤ sortedEigenvalue S i` with `τ > 0` says that `S` is symmetric and has at least `i` eigenvalues,
counted with multiplicity, that are at least `τ` (`card_le_of_le_sortedEigenvalue`,
`le_sortedEigenvalue_of_le_card`).
