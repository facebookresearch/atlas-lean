# Interval Integrable wien Inverse Temperature

For positive scalar values `kB`, `h`, `α`, `ν`, `ρ`, set `A = α * ν ^ 3`.
The function `f(x) = -(kB / (h * ν)) * Real.log (x / A)` is Lebesgue interval-integrable
between `0` and `ρ`, despite its logarithmic singularity near zero. Its assigned value is
`f(0) = 0` because `Real.log 0 = 0`.
