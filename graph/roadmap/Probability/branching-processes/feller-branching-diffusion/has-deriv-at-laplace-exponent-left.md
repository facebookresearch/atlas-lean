# Has Deriv At laplace Exponent left

For every `b`, `r`, `t` and `u` with `1 + b u g_t ≠ 0`, `t ↦ v_t(u)` has derivative
`u e^{r t} (r - b u) / (1 + b u g_t)²` at `t`, where `v_t(u) = laplaceExponent b r t u` and
`g_t = growth r t`: this is `-ψ(u)` times the derivative in `u`
(`hasDerivAt_laplaceExponent_right`), with `ψ(u) = b u² - r u`.
