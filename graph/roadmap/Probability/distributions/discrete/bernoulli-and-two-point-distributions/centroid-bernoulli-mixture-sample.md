# Law of an independent sample from a mixture

For a sample size `n`, mixing proportions `π`
on a set `κ` of components, centroids `μ k` and dispersions `ε k : ι → [0, 1]`, this is the
product measure on `Fin n → ι → Bool` of `n` copies of `centroidBernoulliMixture π μ ε`:
`Measure.pi fun _ : Fin n => centroidBernoulliMixture π μ ε`.

## Sources

- Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods, "Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" (independent and identically distributed rows).
