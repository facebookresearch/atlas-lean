# Stevens' theorem

Drop `n ≥ 1` arcs of length `a ∈ (0, 1)` on the circle of
circumference `1` with independent uniform starting points, and let $G$ be the number of arcs
followed by a gap (`gapCount`). With $K = \min(n, \lfloor 1/a \rfloor)$, for every $g$,

$$P(G = g) = \binom{n}{g} \sum_{k = g}^{K} (-1)^{k - g} \binom{n - g}{k - g} (1 - k a)^{n - 1},$$

an empty sum, equal to `0`, when $g > K$.

## Sources

- M. C. Wendl, K. Kota, G. M. Weinstock and M. Mitreva, *Coverage theories for metagenomic DNA sequencing based on a generalization of Stevens' theorem*, Journal of Mathematical Biology 67 (2013) 1141–1161, Section 4.1 (Stevens' theorem with the limiter `η = min(i, int(1/φ))`, inside the proof of Theorem 1) and Section 2.1 (Theorem 1 with `α = 1`).
