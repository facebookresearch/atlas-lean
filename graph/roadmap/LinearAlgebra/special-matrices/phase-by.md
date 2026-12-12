# Sign phasing by a reference vector

For a finite set `V` of indices, a reference vector
`g : ι → ℝ` and a vector `v : ι → ℝ`, `phaseBy V g v = v` if `0 ≤ centeredInner V v g`, and
`phaseBy V g v = -v` otherwise.

## Sources

- Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results, "Compartmentalization", paragraph 2 and Fig 3c (eigenvectors oriented to have a positive correlation with a phasing track).
