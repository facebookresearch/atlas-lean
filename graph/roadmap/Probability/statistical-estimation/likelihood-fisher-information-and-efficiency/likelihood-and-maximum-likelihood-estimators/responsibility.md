# Responsibilities of a nonnegative finite mixture

For weights `w : ι → κ → ℝ` over a
finite type `κ`, the responsibility of component `j` for observation `i` is

$$r_{ij} = \frac{w_{ij}}{\sum_{k} w_{ik}}.$$

It is the normalization `normalizeWeightsOrZero (w i)` of the row `w i`, which is `0` when the
row sum `∑ k, w i k` is `0`.

## Sources

- M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453, <https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment reassignment by EM", E-step display for `E[x_ij]`.
