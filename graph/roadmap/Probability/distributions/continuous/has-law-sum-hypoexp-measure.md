# Sums of independent exponential variables with distinct rates are hypoexponential

Let
`n ≥ 1`, let `W 0, …, W (n - 1)` be independent real random variables on a probability space, and
suppose that `W i` has the exponential law of rate `u i > 0` for every `i < n`, the rates
`u 0, …, u (n - 1)` being pairwise distinct. Then `W 0 + ⋯ + W (n - 1)` has the hypoexponential
law, with density

$$f_n(x) = \sum_{i < n} \Big(\prod_{j < n,\ j \ne i} \frac{u_j}{u_j - u_i}\Big)\, u_i\,
e^{-u_i x}$$

at `x ≥ 0` and `0` at `x < 0`. Nothing is assumed about `W i` for `i ≥ n`.

## Sources

- R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Appendix A.2, density of `τ'_{l+1}` (with `n = l + 1`).
