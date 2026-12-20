# Homogeneity and normalisation of exponent measure densities

The density of the exponent measure of a $d$-dimensional multivariate Pareto distribution is almost everywhere homogeneous of order $-(d+1)$ and has unit marginal tails. Its marginal on $|I|$ coordinates is almost everywhere homogeneous of order $-(|I|+1)$, and its univariate marginals agree almost everywhere with $y \mapsto y^{-2}$.

Let $d \ge 2$ and $V = \{1, \dots, d\}$, and let $\Lambda$ be the exponent measure of a $d$-dimensional [multivariate Pareto distribution](multivariate-pareto-distribution.md), absolutely continuous with [exponent measure density](exponent-measure-density.md) $\lambda$ and marginals $\lambda_I$. Then:

1. **Homogeneity.** For every $t > 0$, $\lambda(t y) = t^{-(d+1)} \lambda(y)$ for Lebesgue-almost every $y \in [0, \infty)^d \setminus \{0\}$.
2. **Normalised marginals.** For every $i \in V$,

    $$
    \int_{\{y \in [0, \infty)^d : \, y_i > 1\}} \lambda(y) \, dy = 1.
    $$

3. For every nonempty $I \subseteq V$ and every $t > 0$, $\lambda_I(t y_I) = t^{-(|I|+1)} \lambda_I(y_I)$ for Lebesgue-almost every $y_I \in [0, \infty)^{|I|} \setminus \{0\}$.
4. For every $i \in V$, $\lambda_{\{i\}}(y_i) = y_i^{-2}$ for Lebesgue-almost every $y_i > 0$.

For the [pointwise density convention](exponent-measure-density.md) when the Pareto density is positive and continuous, the homogeneity identities and the univariate density formula hold at every point of their stated punctured domains. For every nonempty $I \subseteq V$, the marginal $\lambda_I$ of this representative is finite, strictly positive and continuous on $[0,\infty)^{|I|} \setminus \{0\}$.

## Depends on

- [Exponent measure density and its marginals](exponent-measure-density.md)
- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Almost everywhere with respect to a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Lower Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md)
- [Integrating against a Radon–Nikodym derivative](../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/lintegral-rn-deriv-mul.md)
- [Marginal of a measure with density on a finite product](../../../MeasureTheory/integration/products-of-measures-with-densities/map-remove-nth-with-density.md)
- [Dominated convergence theorem for nonnegative functions](../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Expansion

State the change of variables for a positive dilation of nonnegative Lebesgue integrals on the punctured cone and its coordinate projections, and the almost-everywhere identification of two densities defining the same measure there. Separate homogeneity for arbitrary representatives from pointwise homogeneity and normalisation for the continuous representatives of (L1) and (5). For the pointwise marginal integrals, record a locally uniform integrable domination when the retained argument stays away from zero, and the finiteness, positivity and continuity steps used in the pointwise factorizations.

## Sources

- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), 871–932, [DOI:10.1111/rssb.12355](https://doi.org/10.1111/rssb.12355); locators from the authors' version [arXiv:1812.01734v2](https://arxiv.org/abs/1812.01734v2): Section 2.2, p. 4, properties (L1) and (L2), which the source derives from max-stability and standard Fréchet margins and states for every $y$, and the sentence after Eq. (5) for items 3 and 4; §2.2, p. 5, for the positive continuous Pareto density and its normalization; Section 4, Theorem 1(iii), p. 9, for the regularity of the corresponding marginal densities (in particular for the complete graph).
