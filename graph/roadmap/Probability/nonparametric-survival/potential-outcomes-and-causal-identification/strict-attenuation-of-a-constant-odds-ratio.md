# A constant odds ratio is strictly attenuated by averaging

Let $\nu$ be a probability measure on a measurable space, the law of a covariate, and let $r_0$ and $r_1$ be $\nu$-almost everywhere measurable functions with values in $(0, 1)$ $\nu$-almost everywhere: the risks without and with exposure in the strata of the covariate. Suppose that the odds ratio is constant, that is, for some real $\psi$

$$\frac{r_1}{1 - r_1} = \psi\, \frac{r_0}{1 - r_0} \qquad \nu\text{-almost everywhere},$$

and that $r_0$ is not $\nu$-almost everywhere equal to a constant. Let $m_x = \int r_x \, d\nu$ for $x \in \{0, 1\}$ be the averaged risks and

$$\theta = \frac{m_1 / (1 - m_1)}{m_0 / (1 - m_0)}$$

their odds ratio. If $\psi > 1$, then $1 < \theta < \psi$. If $\psi < 1$, then $\psi < \theta < 1$.

The averages over one law are the group risks when [the exposure is independent of the covariate](constant-mean-differences-and-ratios-collapse.md).

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [A nonnegative function with integral zero vanishes almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)

## Related topics

- [Noncollapsibility of the odds ratio](../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/odds-ratio-collapsibility/marginal-odds-ratio-strictly-between.md): the case of two strata.
- [No association, no change](../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/odds-ratio-collapsibility/marginal-odds-ratio-eq-of-no-assoc.md): two strata with equal risks.

## Sources

- S. Greenland, J. M. Robins and J. Pearl, Confounding and collapsibility in causal inference, Statist. Sci. 14 (1999), 29–46, p. 39 and Table 2 (not read; unverified), crediting M. H. Gail (1986), for two strata; the statement for a general law is derived here. <https://doi.org/10.1214/ss/1009211805>
