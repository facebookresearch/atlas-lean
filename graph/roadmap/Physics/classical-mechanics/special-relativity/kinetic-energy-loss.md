# Kinetic energy loss

The source's kinetic-energy loss: `K₀ - K₁ = L * (LorentzGroup.γ (v / c) - 1)` follows
from `E₀ = E₁ + L`, `H₀ = H₁ + L * LorentzGroup.γ (v / c)`, and the identifications
`H₀ - E₀ = K₀ + C` and `H₁ - E₁ = K₁ + C` with the same additive offset `C`.
Conservation and these identifications are physical hypotheses; their subtraction is algebraic.

For `c > 0` and `|v| ≥ c`, the totalized factor `LorentzGroup.γ (v / c)` is `0`;
at `c = 0`, Lean's `v / c = 0` gives factor `1`. These arithmetic cases have no radiation
interpretation. Physical use requires `c > 0` and `|v| < c`.
