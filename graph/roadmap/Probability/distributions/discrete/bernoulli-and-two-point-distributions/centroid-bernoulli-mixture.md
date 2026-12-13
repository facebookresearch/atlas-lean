# Finite mixture of centroid–dispersion multivariate Bernoulli laws

For mixing proportions
`π`, a probability mass function on a finite set `κ` of components, centroids `μ : κ → ι → Bool`
and dispersions `ε : κ → ι → [0, 1]`, this is the measure on `ι → Bool`
`∑ k, π k • centroidBernoulli (μ k) (ε k)`, written as `Measure.sum` over `κ`.

## Sources

- Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods, "Modeling the P/A matrix via a multivariate Bernoulli Mixture Model", first display.
