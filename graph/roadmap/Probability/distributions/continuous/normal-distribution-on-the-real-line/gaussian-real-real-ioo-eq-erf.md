# Gaussian probability of an open interval

Let `μ` be a real number, `v ≠ 0` a variance
and `a ≤ b`. The Gaussian law `N(μ, v)` gives the interval `(a, b)` the probability
`(erf ((b - μ) / √(2v)) - erf ((a - μ) / √(2v))) / 2`. Chen et al. compute it for `T ~ N(T₀, σ²)`
on the interval `(T₂, T₃)` between their thresholds, and for `S ~ N(S₀, η²)` on
`(S₂, -q T₀ / (1 - q))`.

## Sources

- L. Chen, C. Deng, M. H. Duong and T. A. Han, *On the number of equilibria of the replicator-mutator dynamics for noisy social dilemmas*, Chaos Solitons Fractals 180 (2024), 114565 (preprint arXiv:2303.16558), Section 3.3, case (C3), and Section 4.2 (the probabilities `P(T₂ < T < T₃)` and `P(S₂ < S < -q T₀ / (1 - q))`). The proof here subtracts the half-line probabilities.
