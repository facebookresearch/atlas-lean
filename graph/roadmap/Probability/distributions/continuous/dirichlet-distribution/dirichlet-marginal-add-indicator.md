# Sequential Pólya update of the marginal likelihood

If `ι` is nonempty and `αᵢ > 0` for
every category `i`, then adding one observation of category `j` to counts `c` with total `n`
multiplies the marginal likelihood by the predictive probability `(αⱼ + cⱼ) / (∑ᵢ αᵢ + n)`.

## Sources

- L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633, <https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model", equation (2).
