# Binomial thinning of a negative binomial law

For size `θ > 0`, mean `μ ≥ 0` and
`b ∈ [0, 1]`, if `y` is negative binomial with size `θ` and mean `μ`, with mass
`NB(k; θ, μ) = θ⁽ᵏ⁾ / k! · (θ / (θ + μ)) ^ θ · (μ / (θ + μ)) ^ k`, and `ỹ ∣ y ~ Binomial(y, b)`,
then `ỹ` is negative binomial with the same size `θ` and mean `b μ`. The endpoints are included:
for `b = 0` or `μ = 0` the result is the negative binomial law with size `θ` and mean `0`.

## Sources

- D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21 (2020), 206 (PMC7245910); after Lemma 1 the main text places its generalization to negative binomial distributions in Additional file 1, Section S1.2.
