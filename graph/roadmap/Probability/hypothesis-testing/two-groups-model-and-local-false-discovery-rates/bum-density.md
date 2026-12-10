# Beta-uniform mixture density

For a mixture weight `lam` and a shape parameter `a`,
`f(x | lam, a) = lam + (1 - lam) a x^(a - 1)` with Lean's real power `x ^ (a - 1)` (so
`0 ^ (a - 1) = 0` for `a ≠ 1`), defined for every real `x`; the model takes `0 < x ≤ 1`,
`0 ≤ lam ≤ 1` and `0 < a < 1`.

## Sources

- Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (the distribution of the P-values as the mixture of a uniform noise and a B(a, 1) signal component, with mixture parameter λ and shape parameter a).
