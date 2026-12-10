# Fermi statistics and beta spectra

Work in units with `m_e * c ^ 2 = 1` for energies and `m_e * c = 1` for momenta, and let
`W₀ > 1`. For `W ≥ 1` let `p W = √(W ^ 2 - 1)`, and define the allowed beta spectrum shape
`ρ W = p W * W * (W₀ - W) ^ 2` for `1 ≤ W ≤ W₀` and `ρ W = 0` otherwise; with kinetic energy
`T = W - 1` and endpoint `Q = W₀ - 1` this is the allowed spectrum
`N T ∝ p * E * (Q - T) ^ 2` with a
constant shape factor and the Coulomb correction factor set to `1`. Then:

1. `ρ` is continuous and nonnegative, and positive exactly on `(1, W₀)`; hence `ρ` is integrable
   with `Z = ∫ W, ρ W` satisfying `0 < Z`, and `ρ / Z` is a probability density: it is nonnegative
   with integral `1`;
2. `ρ W / (W₀ - W) ^ 2 → p W₀ * W₀` as `W → W₀⁻`;
3. `ρ W / √(W - 1) → √2 * (W₀ - 1) ^ 2` as `W → 1⁺`;
4. on `(1, W₀)` the Kurie function `√(ρ W / (p W * W))` equals `W₀ - W`.

The density is a mathematical model only: the Coulomb factor, forbidden shapes and every measured
value lie outside it.

## Sources

- "Beta decay", Wikipedia (revision 1387075637), sections "Beta emission spectrum" and "Kurie plot". The originals, E. Fermi, *Versuch einer Theorie der β-Strahlen. I*, Zeitschrift für Physik 88 (1934), 161–177, and F. N. D. Kurie, J. R. Richardson and H. C. Paxton, Physical Review 49 (1936), 368–381, are cited for attribution only and were not consulted.
