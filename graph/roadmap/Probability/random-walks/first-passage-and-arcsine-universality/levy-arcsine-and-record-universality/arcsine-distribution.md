# Arcsine distribution on the unit interval

The **standard arcsine distribution** is the measure $\mu_{\mathrm{arcsin}}$ on
$\mathbb{R}$ defined, for every Borel set $A$, by

$$
\mu_{\mathrm{arcsin}}(A) = \int_A f_{\mathrm{arcsin}}(x)\,dx,
\qquad
f_{\mathrm{arcsin}}(x) =
\begin{cases}
\dfrac{1}{\pi\sqrt{x(1-x)}}, & 0 < x < 1, \\
0, & x \le 0 \text{ or } x \ge 1.
\end{cases}
$$

Here $dx$ denotes Lebesgue measure. The [density](../arcsine-pdfreal.md) has a
[U-shaped graph on the open interval](../arcsine-pdfreal-shape.md) and
[integrates to one](../integral-arcsine-pdfreal.md). The resulting probability
measure [gives full mass to $(0,1)$](../ae-mem-ioo-arcsine-measure.md).

See also its [absolute continuity and Radon–Nikodym derivative](../arcsine-measure-absolutely-continuous.md),
[identification with $\operatorname{Beta}(1/2,1/2)$](../arcsine-measure-eq-beta-measure.md)
and [cumulative distribution function](../cdf-arcsine-measure.md).

## Sources

- ATLAS, [`ProbabilityTheory.arcsinePDFReal` and `ProbabilityTheory.arcsineMeasure`](https://github.com/facebookresearch/atlas-lean/blob/3a2d6380ed21fc47500d20ab34cce90163d98eac/MathlibExt/Probability/Distributions/Arcsine.lean#L83-L92).
- ATLAS, [`ProbabilityTheory.isProbabilityMeasure_arcsineMeasure`](https://github.com/facebookresearch/atlas-lean/blob/3a2d6380ed21fc47500d20ab34cce90163d98eac/MathlibExt/Probability/Distributions/Arcsine.lean#L156-L158).
- Mathlib, [the mass of a measurable set under a measure with density](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/WithDensity.lean#L38-L45).
