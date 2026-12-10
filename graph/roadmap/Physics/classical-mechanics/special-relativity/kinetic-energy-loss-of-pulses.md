# Kinetic energy loss of pulses

Let `φ` be the emission angle of one of two opposite pulses to the relative-motion
axis, with signed observer speed `v` along that axis and rest-frame energy `L / 2` per pulse.
The source's transformed energies are
`Pminus = (L / 2) * LorentzGroup.γ (v / c) * (1 - v * Real.cos φ / c)` and
`Pplus = (L / 2) * LorentzGroup.γ (v / c) * (1 + v * Real.cos φ / c)`.
Rest-frame conservation `E₀ = E₁ + L`, moving-frame conservation
`H₀ = H₁ + (Pminus + Pplus)`, and the shared identifications `H₀ - E₀ = K₀ + C` and
`H₁ - E₁ = K₁ + C` imply `K₀ - K₁ = L * (LorentzGroup.γ (v / c) - 1)`.

This real identity is algebraic. For `c > 0` and `|v| ≥ c`, the totalized factor
`LorentzGroup.γ (v / c)` is `0`; at `c = 0`, Lean's `v / c = 0` gives factor `1`.
These arithmetic cases have no radiation interpretation. Physical use requires
`c > 0` and `|v| < c`.
