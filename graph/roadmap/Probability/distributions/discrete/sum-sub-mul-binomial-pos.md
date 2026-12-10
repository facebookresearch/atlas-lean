# The derivative of a binomial expectation is positive on `(0, 1)`

If `h k ≤ h (k + 1)`
for every `k < n` and `h 0 < h n`, then for `0 < p < 1` the derivative
`∑_{k < n} (h (k + 1) - h k) n C(n - 1, k) p^k (1 - p)^(n - 1 - k)` of
`q ↦ ∑_{j=0}^{n} C(n, j) q^j (1 - q)^(n - j) h j` at `p`
(`ProbabilityTheory.hasDerivAt_sum_binomial_mul`) is positive.

## Sources

- derived here; each term is nonnegative and the term of an increment `h k < h (k + 1)` is positive.
