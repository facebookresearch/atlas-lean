# Gaussian probability of an open upper half-line

Let `μ` and `a` be real numbers and
`v ≠ 0` a variance. The Gaussian law `N(μ, v)` gives the half-line `(a, ∞)` the probability
`(1 - erf ((a - μ) / √(2v))) / 2`. Chen et al. compute it for `T ~ N(T₀, σ²)` at their threshold
`a = T₃`, and for `S ~ N(S₀, η²)` at `a = -q T₀ / (1 - q)`.

## Sources

- L. Chen, C. Deng, M. H. Duong and T. A. Han, *On the number of equilibria of the replicator-mutator dynamics for noisy social dilemmas*, Chaos Solitons Fractals 180 (2024), 114565 (preprint arXiv:2303.16558), Sections 3.2 and 4.1 (the probabilities `P(T > T₃)` and `P(S > -q T₀ / (1 - q))`). The proof here uses the closed half-line `[a, ∞)`, which has the same probability, as the law has no atoms.
