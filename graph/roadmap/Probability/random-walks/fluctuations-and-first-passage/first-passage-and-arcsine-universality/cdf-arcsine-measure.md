# Cumulative distribution function of the arcsine law

For the [standard arcsine law](levy-arcsine-and-record-universality/arcsine-distribution.md)
$\mu_{\mathrm{arcsin}}$ and every real $x$,

$$
F_{\mathrm{arcsin}}(x) = \mu_{\mathrm{arcsin}}\bigl((-\infty,x]\bigr) =
\begin{cases}
0, & x \le 0, \\
\dfrac{2}{\pi}\arcsin(\sqrt{x}), & 0 < x < 1, \\
1, & x \ge 1.
\end{cases}
$$

## Sources

- ATLAS, [`ProbabilityTheory.cdf_arcsineMeasure`](https://github.com/facebookresearch/atlas-lean/blob/3a2d6380ed21fc47500d20ab34cce90163d98eac/MathlibExt/Probability/Distributions/Arcsine.lean#L247-L254).
- Mathlib, [`ProbabilityTheory.cdf_eq_real`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/CDF.lean#L77-L82) for the CDF of a probability measure.
