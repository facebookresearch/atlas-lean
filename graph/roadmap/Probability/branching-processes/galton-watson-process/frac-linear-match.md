# Frac Linear Match

The fractional-linear function with fixed point `q` and slope `γ` at `q`: `fracLinear π ρ`
with `π = (1 - γ) / (1 - q γ)` and `ρ = q π` (Bürger 2026, eq. (3.4)). For `q ∉ {0, 1}` and
`q γ ≠ 1` it is the unique fractional-linear function with value `q` and slope `γ` at `q`
(`fracLinearMatch_self`, `hasDerivAt_fracLinearMatch_self`, `eq_fracLinearMatch_of_hasDerivAt`).
For `0 < q < 1` and `0 ≤ γ < 1` its iterates at `0` are `q (1 - γ ^ n) / (1 - γ ^ n q)`
(`iterate_fracLinearMatch_zero`).
