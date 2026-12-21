# Coefficients of the characteristic polynomial of a `3 × 3` matrix

For a `3 × 3` matrix
`M` over a commutative ring, the coefficients of `λ²`, `λ` and `1` in the characteristic polynomial
of `M` are `-tr M`, the sum `M₀₀ M₁₁ - M₀₁ M₁₀ + (M₀₀ M₂₂ - M₀₂ M₂₀) + (M₁₁ M₂₂ - M₁₂ M₂₁)` of the
principal `2 × 2` minors, and `-det M`.

## Sources

- derived here from `Matrix.charpoly_fin_three`.
