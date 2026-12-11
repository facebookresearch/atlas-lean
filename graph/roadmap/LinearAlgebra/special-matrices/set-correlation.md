# Sample correlation over a finite set

For a finite set `V` of indices and vectors
`v g : ι → ℝ`,
`setCorrelation V v g = centeredInner V v g / (√(centeredInner V v v) * √(centeredInner V g g))`,
the Pearson correlation of the values of `v` and `g` on `V`. Lean convention: the quotient is
`0` when its denominator is `0`.

## Sources

- Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results, "Compartmentalization", paragraph 2 and Fig 3c (correlation of eigenvectors with a phasing track).
