# Mass loss of conservation

With `c : SpeedOfLight` (so `c > 0`), let `φ` be the emission angle of one of two
opposite pulses to the relative-motion axis, and let `v` be signed observer speed along it.
Each pulse has rest-frame energy `L / 2`. Their transformed energies are
`Pminus(v) = (L / 2) * LorentzGroup.γ (v / c) * (1 - v * Real.cos φ / c)` and
`Pplus(v) = (L / 2) * LorentzGroup.γ (v / c) * (1 + v * Real.cos φ / c)`.
Assume rest-frame conservation `E₀ = E₁ + L` and, for every subluminal `|v| < c`,
moving-frame conservation `H₀(v) = H₁(v) + (Pminus(v) + Pplus(v))` and the identifications
`Hᵢ(v) - Eᵢ = Kᵢ(v) + C(v)` with the same offset before and after emission.
These moving-frame hypotheses apply to observer speeds of either sign.

Together with the Newtonian limits `Kᵢ(v) / v² → mᵢ / 2` for `i = 0, 1`, these hypotheses
imply `m₀ - m₁ = L / c²`. Both limits are two-sided and punctured at zero; they are physical
hypotheses, not definitions of energy or mass. The pulse-energy formulas are physical input
from the plane-wave transformation. This is the source's radiation argument ending in
its italicized mass-loss conclusion.
