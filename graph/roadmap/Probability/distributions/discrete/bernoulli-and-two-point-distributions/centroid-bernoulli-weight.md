# Centroid–dispersion multivariate Bernoulli probability

For a centroid `μ : ι → Bool`,
real dispersions `ε : ι → ℝ` and a binary vector `x : ι → Bool` over a finite index set `ι`, with
`false` and `true` read as `0` and `1` and `|x_j - μ_j| = (x j ^^ μ j).toNat` the indicator that
`x j ≠ μ j`, this is

$$f(x) = \prod_{j \in \iota}
  \varepsilon_j^{|x_j - \mu_j|} (1 - \varepsilon_j)^{1 - |x_j - \mu_j|}.$$

It is defined for every real `ε`.

## Sources

- G. Gautreau, A. Bazin, M. Gachet, et al., "PPanGGOLiN: depicting microbial diversity via a partitioned pangenome graph", PLoS Comput. Biol. 16(3) (2020), e1007732, Materials and Methods, "Modeling the P/A matrix via a multivariate Bernoulli Mixture Model", first display.
