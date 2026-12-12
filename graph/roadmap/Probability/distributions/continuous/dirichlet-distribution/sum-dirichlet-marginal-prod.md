# Merging the second coordinate of the categories

Let `ι` and `κ` be nonempty finite sets
and `α (i, j) > 0` for every category `(i, j)` of `ι × κ`. For every sequence `s` of `N` first
coordinates, summing the marginal likelihood of the ordered pair sample `(s k, t k)` over all
sequences `t` of second coordinates gives the marginal likelihood of `s` with the parameters
`∑ⱼ α (i, j)`. So on samples of first coordinates the pair model and the model with the summed
parameters have the same marginal likelihoods.

## Sources

- L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633, <https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model", the consistency condition `λ = 20 λ'` stated after equation (3).
