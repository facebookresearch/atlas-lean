# The standard arcsine density

For each real $x$, define

$$
f_{\mathrm{arcsin}}(x) =
\begin{cases}
\dfrac{1}{\pi\sqrt{x(1-x)}}, & 0 < x < 1, \\
0, & x \le 0 \text{ or } x \ge 1.
\end{cases}
$$

In particular, the values at both endpoints are zero. For the one-sided
limits from inside the interval, see [Shape of the arcsine density](arcsine-pdfreal-shape.md).

## Sources

- ATLAS, [`ProbabilityTheory.arcsinePDFReal`](https://github.com/facebookresearch/atlas-lean/blob/3a2d6380ed21fc47500d20ab34cce90163d98eac/MathlibExt/Probability/Distributions/Arcsine.lean#L83-L84).
