# EM minorization for nonnegative finite mixtures

If `w i j ≥ 0` and `w' i j ≥ 0` for
every `i` and `j`, then, with `r = responsibility w`,

$$\Bigl(\prod_i \sum_j w_{ij}\Bigr) \prod_{i,j} {w'_{ij}}^{r_{ij}}
  \le \Bigl(\prod_i \sum_j w'_{ij}\Bigr) \prod_{i,j} w_{ij}^{r_{ij}}.$$

## Sources

- M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453, <https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model" (complete-data likelihood) and "Parameter estimation and fragment reassignment by EM" (E-step display).
