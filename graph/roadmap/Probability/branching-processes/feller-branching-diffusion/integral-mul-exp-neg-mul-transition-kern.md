# The first moment against `e^{-u y}`

For `b > 0`, `t ≥ 0`, `x ≥ 0` and `u > 0`,
`∫ y e^{-u y} κ_t(x)(dy) = x ∂ᵤv_t(u) e^{-x v_t(u)}`, with
`∂ᵤv_t(u) = e^{r t} / (1 + b u g_t)²` (`hasDerivAt_laplaceExponent_right`): the derivative in `u`
of `-∫ e^{-u y} κ_t(x)(dy) = -e^{-x v_t(u)}`.
