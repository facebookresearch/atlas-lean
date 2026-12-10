# Removing binomially missed items is binomial thinning

For every s-finite measure `ν` on
`ℕ` and every `p ∈ [0, 1]`, the image of the measure `ν ⊗ₘ binomialKernel p` under
`(y, d) ↦ y - d` is `binomialThinning (σ p) ν`, the binomial thinning with retention probability
`σ p = 1 - p`. For a probability law `ν`: if `y ~ ν` and `d ∣ y ~ Binomial(y, p)`, each of the `y`
items being missed independently with probability `p`, the count `y - d` of items kept has law
`binomialThinning (σ p) ν`.

## Sources

- derived here, from `map_sub_binomial`.
