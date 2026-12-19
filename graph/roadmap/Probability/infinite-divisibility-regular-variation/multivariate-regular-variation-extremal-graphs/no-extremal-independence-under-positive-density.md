# No independence between complementary blocks of a single-exceedance vector

For a multivariate Pareto vector with a positive continuous density, each single-exceedance vector fails to split into two independent nonempty blocks of coordinates.

Let $d \ge 2$, $V = \{1, \dots, d\}$ and $\mathcal{L} = \{y \in [0, \infty)^d : \|y\|_\infty > 1\}$. Let $Y$ follow a [multivariate Pareto distribution](multivariate-pareto-distribution.md) whose exponent measure is absolutely continuous, and suppose $Y$ admits a positive continuous density on $\mathcal{L}$. For $k \in V$, let $Y^{(k)}$ be $Y$ conditioned on $\{Y_k > 1\}$. Let $A$ and $C$ be nonempty disjoint subsets of $V$ with $A \cup C = V$. Then for every $k \in V$, the blocks $Y^{(k)}_A$ and $Y^{(k)}_C$ are not independent.

## Depends on

- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md)
- [Independence of σ-fields, random variables and events](../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Exponent measure density and its marginals](exponent-measure-density.md)
- [Integrating against a Radon–Nikodym derivative](../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/lintegral-rn-deriv-mul.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Exponent measure density and its marginals](exponent-measure-density.md)
- [Densities of the single-exceedance vectors](single-exceedance-density.md)
- [Homogeneity and normalisation of exponent measure densities](exponent-measure-density-homogeneity.md)
- [Markov properties of positive densities on decomposable graphs](markov-properties-of-positive-densities.md)

## Sources

- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), 871–932, [DOI:10.1111/rssb.12355](https://doi.org/10.1111/rssb.12355); locators from the authors' version [arXiv:1812.01734v2](https://arxiv.org/abs/1812.01734v2): Section 3, p. 8, the paragraph after Proposition 1; Appendix F, p. 29, the first paragraph of the proof of Theorem 1, which uses it for a single $k$.
