# Mean in the success-probability parametrization

For a real shape `r ≥ 0` and a success
probability `p ∈ (0, 1]`, `∑ₖ k · negBinomialPMF r p k = r (1 - p) / p`.

## Sources

- derived here: for `r > 0` it is `hasSum_mul_negBinomialReal` at `μ = r (1 - p) / p`, since `r / (r + μ) = p` (`negBinomialReal_eq_negBinomialPMF`); for `r = 0` every term vanishes.
