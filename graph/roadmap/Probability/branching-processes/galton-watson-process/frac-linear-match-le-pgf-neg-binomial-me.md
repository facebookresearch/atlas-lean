# Fractional-linear comparison for negative-binomial offspring

**Fractional-linear comparison for negative-binomial offspring** (Bürger 2026, Theorem 4.6,
with the parametrization (4.22)–(4.23)). Let `r ≥ 2` be a natural number and `μ > 1`, and let
`q` be the extinction probability of the Galton–Watson process whose offspring law is the negative
binomial law `negBinomialMeasure r μ` with size `r` and mean `μ` (`mean_negBinomialMeasure`); on
`[-1, 1]` its generating function is `φ x = (p / (1 - (1 - p) x)) ^ r` with `p = r / (r + μ)`
(`pgf_negBinomialMeasure`), so that `μ = r (1 - p) / p`. Then `q = ζ ^ r` for some `ζ ∈ (0, 1)`
with `p = ζ (1 - ζ ^ r) / (1 - ζ ^ (r + 1))`, and the fractional-linear function
`φ_FL = fracLinearMatch q γ` with value `q` and slope `γ = extinctionRate (negBinomialMeasure r μ)`
at `q` satisfies `φ_FL x ≤ φ x` for every `x ∈ [0, q]`, with equality iff `x = q`.
