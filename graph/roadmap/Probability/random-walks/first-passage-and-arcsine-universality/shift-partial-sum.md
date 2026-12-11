# Partial sums of a cyclic shift

For a real sequence `x` and `n, j, k ∈ ℕ`,
`shiftPartialSum x n j k = ∑_{m < k} x ((j + m) % n)`. For `j < n` and `k ≤ n` this is the
`k`-th partial sum of the cyclic shift `x_j, …, x_{n-1}, x₀, …, x_{j-1}` of `x₀, …, x_{n-1}`.

## Sources

- introduced here, for the partial sums `s_k^{(ν)}` of the cyclic permutation `c_ν` of L. Takács, *Theory of Random Fluctuations*, manuscript (1973; EURANDOM release, 2016), Chapter II, §19, equation (1) (p. II-23), which are defined there for `n` real numbers and `k = 0, 1, …, n`.
