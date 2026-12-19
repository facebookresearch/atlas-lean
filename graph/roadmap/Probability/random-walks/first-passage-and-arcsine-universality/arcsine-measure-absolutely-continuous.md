# Absolute continuity of the arcsine law

Let $\lambda$ be Lebesgue measure on $\mathbb{R}$ and $\mu_{\mathrm{arcsin}}$
the [standard arcsine law](levy-arcsine-and-record-universality/arcsine-distribution.md).
Then $\mu_{\mathrm{arcsin}}$ is absolutely continuous with respect to $\lambda$,
and its Radon–Nikodym derivative satisfies

$$
\frac{d\mu_{\mathrm{arcsin}}}{d\lambda}(x) = f_{\mathrm{arcsin}}(x)
\quad \text{for } \lambda\text{-almost every } x.
$$

Here the [arcsine density](arcsine-pdfreal.md) $f_{\mathrm{arcsin}}$ is viewed
as a function with values in $[0,+\infty]$.

## Sources

- ATLAS, [`ProbabilityTheory.arcsineMeasure_absolutelyContinuous`](https://github.com/facebookresearch/atlas-lean/blob/3a2d6380ed21fc47500d20ab34cce90163d98eac/MathlibExt/Probability/Distributions/Arcsine.lean#L166-L170) and [nonnegativity of the density](https://github.com/facebookresearch/atlas-lean/blob/3a2d6380ed21fc47500d20ab34cce90163d98eac/MathlibExt/Probability/Distributions/Arcsine.lean#L103-L107).
