# Normalisation of the arcsine density

The [arcsine density](arcsine-pdfreal.md) $f_{\mathrm{arcsin}}$, taken to be
zero off $(0,1)$, has Lebesgue integral

$$
\int_{\mathbb{R}} f_{\mathrm{arcsin}}(x)\,dx = 1.
$$

## Sources

- ATLAS, [`ProbabilityTheory.integral_arcsinePDFReal`](https://github.com/facebookresearch/atlas-lean/blob/3a2d6380ed21fc47500d20ab34cce90163d98eac/MathlibExt/Probability/Distributions/Arcsine.lean#L148-L150), using [normalisation of the beta density](../../../distributions/continuous/beta-laws-and-order-statistics/beta-distribution/integral-beta-pdfreal.md) at $\alpha=\beta=1/2$.
