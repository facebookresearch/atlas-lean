# Autissier's invariant through the normalized theta function

For
`τ ∈ Siegel.upperHalfSpace g`, `Siegel.autissierInvariant τ` is the negated signed integral
`-∫ log |F_τ|` over the cube `[0, 1)^g × [0, 1)^g` of the logarithm of the norm of the normalized
theta function `F_τ = Siegel.normalizedTheta τ`, the zeros of `F_τ` included: with
`ℓ(p, q) = ENNReal.log |F_τ(τ p + q)|` (values in `EReal`, `log 0 = -∞`), it is `∫ ℓ⁻ - ∫ ℓ⁺`
in `EReal`, where `ℓ⁺ = ℓ.toENNReal` and `ℓ⁻ = (-ℓ).toENNReal`.
