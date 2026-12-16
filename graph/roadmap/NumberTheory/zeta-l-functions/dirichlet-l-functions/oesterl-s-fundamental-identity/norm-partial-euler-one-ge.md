# Oesterlé's lower bound for the partial Euler product at 1

Let `α_p, β_p, α'_p, β'_p`
satisfy Oesterlé's condition (C2), `|α_p|, |β_p|, |α'_p|, |β'_p| ≤ √p`, let `G_p` be the Euler
factors and `G(U, s) = ∏_{p<U} G_p(s)` the partial Euler product. Let `V > 1` and `P` be a finite
set of primes below `U`, with `α'_p = β'_p = 0` for every `p ∈ P`. Among the primes below `U`
outside `P`, all factors are identically one except possibly at a single prime, which must be at
least `V` (`LocalShapeBelow`). Then `|G(U, 1)| ≥ α₂ ∏_{p ∈ P} |G_p(1)|` with
`α₂ = ((1 - V^{-1/2}) / (1 + V^{-1/2}))²`.

In Oesterlé's application `P` is the set of primes `p < U` dividing `d` (all of them lie in his
`P(d)`, the largest prime divisor of `d` being `≥ U` by Lemme 1), and the description of the
Euler factors comes from (C1) and Lemme 1.

## Sources

- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, with `P(d)` restricted to the primes below `U` (recomputed).
