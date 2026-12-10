# Fractional-linear bounds for Poisson offspring

**Fractional-linear bounds for Poisson offspring** (Bürger 2026, Corollary 4.2). For `m > 1`,
the probability `P⁽ⁿ⁾` of extinction by generation `n` of the Galton–Watson process with Poisson
offspring law of mean `m` satisfies the bounds of `law_real_zero_mem_Icc_of_fracLinearMatch_le`,
with `q = extinctionProb (poissonMeasure m)` and `γ = extinctionRate (poissonMeasure m)`:
`q (1 - γ ^ n) / (1 - γ ^ n q) ≤ P⁽ⁿ⁾ ≤ q`, and equivalently
`S ≤ 1 - P⁽ⁿ⁾ ≤ S / (1 - γ ^ n (1 - S))` with `S = 1 - q`, for every `n`.
