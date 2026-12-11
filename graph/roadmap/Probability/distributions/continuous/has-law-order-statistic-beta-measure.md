# Order statistics of uniform variables have beta laws

Let `X 0, …, X (n - 1)` be mutually
independent measurable real random variables on a measure space `(Ω, μ)`, each with the uniform
law `volume.restrict [0, 1]` on `[0, 1]`. Then for every `0`-based index `i`, the
`(i + 1)`-th smallest value `orderStatistic (X · ω) i` has the beta law `Beta(i + 1, n - i)`.

## Sources

- Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.1, Eq. (2) ("X(i) ∼ B(i, n − i + 1)" for P-values uniform under the null hypothesis); A. Adhikari and J. Pitman, *Probability for Data Science*, Chapter 17, Section 4 "Beta Densities with Integer Parameters" (the kth order statistic of n i.i.d. uniform (0, 1) variables has the beta density with parameters k and n − k + 1).
