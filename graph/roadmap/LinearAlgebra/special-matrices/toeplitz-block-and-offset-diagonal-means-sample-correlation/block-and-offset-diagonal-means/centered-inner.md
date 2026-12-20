# Centered inner product over a finite set

For a finite set `V` of indices and vectors
`v g : ι → ℝ`, `centeredInner V v g = ∑ i ∈ V, (v i - 𝔼 V v) * (g i - 𝔼 V g)`, where `𝔼 V v`
is the mean `Finset.expect V v` of `v` over `V`. Lean convention: the mean over an empty set is
`0`, and then so is the sum.

## Sources

- Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results, "Compartmentalization", paragraph 2 and Fig 3c (correlation of eigenvectors with a phasing track).
