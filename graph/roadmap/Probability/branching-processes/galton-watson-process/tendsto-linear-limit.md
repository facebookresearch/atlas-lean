# Martingale limit of the linear replication process

Let `U` be an array of independent
variables uniform on `[0, 1]` under a probability measure `μ`, let `0 < v ≤ 1` and let `z₀` be an
initial number. Then almost surely `process (fun _ ↦ v) U z₀ n / (1 + v) ^ n` converges to
`linearLimit v U z₀`, which is square integrable with mean `z₀` and variance
`z₀ (1 - v) / (1 + v)`.

## Sources

- P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Eq. (4) and the paragraph before it, and The relation to actual observations (variance `z(1 - v)/(1 + v)`), https://doi.org/10.1007/s00285-017-1154-1.
