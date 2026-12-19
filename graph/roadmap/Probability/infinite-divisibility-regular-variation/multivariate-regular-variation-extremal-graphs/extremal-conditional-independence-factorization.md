# Extremal conditional independence as a factorization of the exponent measure density

For a multivariate Pareto vector with a positive continuous density, extremal conditional independence of two blocks of coordinates given the remaining ones already follows from the conditional independence for one single-exceedance vector conditioned on a coordinate of the conditioning block, and it is equivalent to a factorization of the exponent measure density.

Let $d \ge 2$, $V = \{1, \dots, d\}$ and $\mathcal{L} = \{y \in [0, \infty)^d : \|y\|_\infty > 1\}$. Let $Y$ follow a [multivariate Pareto distribution](multivariate-pareto-distribution.md) whose exponent measure $\Lambda$ is absolutely continuous, and suppose that $Y$ has a positive continuous density $f_Y$ on $\mathcal{L}$. Use the [pointwise exponent measure density](exponent-measure-density.md) $\lambda$ associated with $f_Y$ and its marginals $\lambda_I$. For $k \in V$, let $Y^{(k)}$ be $Y$ conditioned on $\{Y_k > 1\}$. Let $A$, $B$ and $C$ be nonempty, pairwise disjoint subsets of $V$ with $A \cup B \cup C = V$. The following are equivalent.

1. $Y_A \perp_e Y_C \mid Y_B$: [extremal conditional independence](extremal-conditional-independence.md) of $Y_A$ and $Y_C$ given $Y_B$, that is, for every $k \in V$, $Y^{(k)}_A$ and $Y^{(k)}_C$ are conditionally independent given $Y^{(k)}_B$.
2. For some $k \in B$, $Y^{(k)}_A$ and $Y^{(k)}_C$ are conditionally independent given $Y^{(k)}_B$.
3. The exponent measure density factorizes as

    $$
    \lambda(y) = \frac{\lambda_{A \cup B}(y_{A \cup B}) \, \lambda_{B \cup C}(y_{B \cup C})}{\lambda_B(y_B)} \qquad \text{for all } y \in \mathcal{L} \cap (0,\infty)^d.
    $$

## Depends on

- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md)
- [Extremal conditional independence and extremal graphical models](extremal-conditional-independence.md)
- [Exponent measure density and its marginals](exponent-measure-density.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Regular conditional distribution (measure-valued family)](../../foundations/regular-conditional-distributions/regular-conditional-distribution.md)
- [Independence of σ-fields, random variables and events](../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Integrating against a Radon–Nikodym derivative](../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/lintegral-rn-deriv-mul.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Densities of the single-exceedance vectors](single-exceedance-density.md)
- [Homogeneity and normalisation of exponent measure densities](exponent-measure-density-homogeneity.md)
- [Markov properties of positive densities on decomposable graphs](markov-properties-of-positive-densities.md)

## Sources

- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), 871–932, [DOI:10.1111/rssb.12355](https://doi.org/10.1111/rssb.12355); locators from the authors' version [arXiv:1812.01734v2](https://arxiv.org/abs/1812.01734v2): Section 3, Definition 1 and Proposition 1, p. 8; proof in Appendix F, pp. 28–29, using $y_k>0$ for the dilation in the forward direction. The source writes the conditioning block as $B$, as here, and $Y^k$ for $Y^{(k)}$.
