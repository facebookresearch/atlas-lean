# EM ascent for nonnegative finite mixtures

Let `w i j ≥ 0` and `w' i j ≥ 0` for every
`i` and `j`, let `P` be a real number and `P' ≥ 0`, and write `r = responsibility w`. If the
surrogate does not decrease,

$$\Bigl(\prod_{i,j} w_{ij}^{r_{ij}}\Bigr) P \le \Bigl(\prod_{i,j} {w'_{ij}}^{r_{ij}}\Bigr) P',$$

then the penalized likelihood does not decrease:

$$\Bigl(\prod_i \sum_j w_{ij}\Bigr) P \le \Bigl(\prod_i \sum_j w'_{ij}\Bigr) P'.$$

## Sources

- M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453, <https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment reassignment by EM" (the EM iteration of the E-step and M-step displays).
