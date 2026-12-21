# Inverse-gamma law truncated to an interval

For real numbers `a` (shape), `r` (rate), `L`
and `U`, `truncInvGammaMeasure a r L U` is the inverse-gamma law `invGammaMeasure a r`
conditioned on the interval `[L, U]`: the measure `μ [L, U]⁻¹ • μ.restrict [L, U]` with
`μ = invGammaMeasure a r`, computed in `[0, ∞]`.

## Sources

- X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1 ("Gaussian mixture model") and Section 2.4 ("Prior setting"), doi:10.1093/bioinformatics/btq725.
