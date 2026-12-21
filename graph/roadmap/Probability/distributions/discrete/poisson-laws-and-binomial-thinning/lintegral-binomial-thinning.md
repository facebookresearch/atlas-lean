# Thinning scales the mean

For every measure `ν` on `ℕ` and `b ∈ [0, 1]`,
`∫⁻ k, k ∂(binomialThinning b ν) = b · ∫⁻ n, n ∂ν` in `ℝ≥0∞`: if `y ~ ν` and
`ỹ ∣ y ~ Binomial(y, b)`, then `E ỹ = b E y`, by the law of total expectation. No finiteness of
the mean is assumed; an infinite mean `E y = ∞` gives `E ỹ = ∞` for `b > 0` and `E ỹ = 0` for
`b = 0`.

## Sources

- D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21 (2020), 206 (PMC7245910), Note 1 after Eq. (2) (law of total expectation).
