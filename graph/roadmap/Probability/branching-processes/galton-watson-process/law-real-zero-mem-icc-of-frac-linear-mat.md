# Fractional-linear bounds on the extinction probabilities

**Fractional-linear bounds on the extinction probabilities** (Bürger 2026, Proposition 3.1,
by Seneta's comparison argument). Let `ν` be an offspring law whose Galton–Watson process has
extinction probability `q = extinctionProb ν ∈ (0, 1)`, let `γ = extinctionRate ν` be the slope
of its generating function `φ = pgf id ν` at `q`, and let `φ_FL = fracLinearMatch q γ` be the
fractional-linear function with value `q` and slope `γ` at `q`. If `φ_FL x ≤ φ x` for every
`x ∈ [0, q]`, then for every `n` the probability `P⁽ⁿ⁾ = P(Z_n = 0)` of extinction by generation
`n` satisfies `q (1 - γ ^ n) / (1 - γ ^ n q) ≤ P⁽ⁿ⁾ ≤ q`, and equivalently the probability
`S⁽ⁿ⁾ = 1 - P⁽ⁿ⁾` of survival to generation `n` satisfies `S ≤ S⁽ⁿ⁾ ≤ S / (1 - γ ^ n (1 - S))`
with `S = 1 - q`.
