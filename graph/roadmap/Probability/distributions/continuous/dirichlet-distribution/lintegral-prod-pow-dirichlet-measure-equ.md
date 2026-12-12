# Dirichlet integral over enumerated categories

For an enumeration
`e : ι ≃ Fin (n + 1)` and `αᵢ > 0` for every `i : ι`, integrating
`∏ᵢ ENNReal.ofReal (θ (e i)) ^ cᵢ` against the Dirichlet distribution with the parameters
`α ∘ e.symm` gives `dirichletMarginal α c`.

## Sources

- L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633, <https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model", equations (2) and (3).
