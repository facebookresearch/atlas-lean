# Invertibility of `1 - c • P` for a stochastic matrix `P`

If `P` is row-stochastic and
`|c| < 1`, the matrix `1 - c • P` is invertible.

## Sources

- derived here: a solution of `x = c • (P *ᵥ x)` satisfies `|x i| ≤ |c| max_j |x j|` for every `i`, so it vanishes. `Matrix.isUnit_one_sub_of_spectralRadius_lt_one` proves the invertibility of `1 - K` for any `K` of spectral radius below `1`.
