# Log marginal likelihood versus the maximized log-likelihood

Let `ι` be nonempty and
`αᵢ > 0` for every category `i`. There is a constant `K ≥ 0`, depending only on `α`, such that
for all counts `c` with total `n = ∑ᵢ cᵢ`,
`|log (dirichletMarginal α c) - ∑ᵢ cᵢ log (cᵢ / n)| ≤ K (1 + log n)`, where terms with
`cᵢ = 0` contribute `0`.

## Sources

- L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633, <https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model", the Stirling approximation used to derive equation (5).
