# Fractional-linear comparison for Poisson offspring

**Fractional-linear comparison for Poisson offspring** (Bürger 2026, Theorem 4.1). Let
`m > 1` and let `q` be the extinction probability of the Galton–Watson process with Poisson
offspring law of mean `m` (Mathlib's `poissonMeasure m`, whose mean is `m` by
`MathlibExt.Biology.PopulationGenetics.Haldane.mean_poissonMeasure`), whose generating function is
`φ x = exp (m (x - 1))` (`pgf_poissonMeasure'`). Then the fractional-linear function
`φ_FL = fracLinearMatch q γ` with value `q` and slope `γ = extinctionRate (poissonMeasure m)` at `q`
satisfies `φ_FL x ≤ φ x` for every `x ∈ [0, 1]`, with equality only at `x = q` and `x = 1`.
