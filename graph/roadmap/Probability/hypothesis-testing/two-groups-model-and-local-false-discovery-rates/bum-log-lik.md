# Beta-uniform mixture log-likelihood

For data `x : Fin m → ℝ`,
`∑_l log f(x_l | lam, a)`, the sum of `Real.log (bumDensity lam a (x l))` (Lean's `Real.log`, with
`log 0 = 0`).

## Sources

- Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (the log likelihood of the mixture for given data x = x₁, …, xₙ).
