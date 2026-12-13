# Generating function of a row of a binomial chain

For every real `ξ` and `x`,
`∑_j P(i, j) x^j = (1 - ξ i + ξ i x)^N` for `P = matrix N ξ`; for `0 ≤ ξ i ≤ 1` this is
`E[x^{X'}]` for `X' ∼ Bin(N, ξ i)`.

## Sources

- the binomial theorem (`ProbabilityTheory.sum_binomial_mul_pow`).
