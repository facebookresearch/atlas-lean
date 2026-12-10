# Wien inverse temperature

For positive scalar values `kB`, `h`, `α`, `ν`, `T`, `ρ`, set `A = α * ν ^ 3`.
Assume the Wien model equality `ρ = A * Real.exp (-(h * ν) / (kB * T))`.
Then `1 / T = -(kB / (h * ν)) * Real.log (ρ / A)` (§4).
