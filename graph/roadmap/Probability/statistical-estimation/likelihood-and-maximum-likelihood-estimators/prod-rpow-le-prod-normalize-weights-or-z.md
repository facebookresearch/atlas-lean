# Gibbs' inequality with the zero-total convention

If `A j ≥ 0` for every `j` and `p` is a
probability vector, then

$$\prod_j p_j^{A_j} \le \prod_j \operatorname{normalizeWeightsOrZero}(A)_j^{A_j}.$$

This is `Convexity.StdSimplex.prod_rpow_le_prod_rpow_normalizeWeights` for `A` with positive total;
when every `A j` is `0` both sides are `1`.

## Sources

- M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453, <https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment reassignment by EM", M-step display for the MAP estimates.
