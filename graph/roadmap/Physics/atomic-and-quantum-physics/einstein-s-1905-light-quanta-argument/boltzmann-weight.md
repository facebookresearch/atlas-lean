# Boltzmann weight

For positive scalar values `kB`, `h`, `α`, `ν`, `δ`, `E`, `V`, `V₀`, `W`, write
`S(v) = wienEntropy kB h α ν δ E v` for positive `v`.
If `S(V) - S(V₀) = kB * Real.log W`, then the analytic relative weight is
`W = (V / V₀) ^ (E / (h * ν))`, using `Real.rpow` (§§5-6).
No subvolume condition is assumed; this does not construct an event probability.
