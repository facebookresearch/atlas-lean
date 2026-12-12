# Density factorization of extremal tree models

The density of a multivariate Pareto extremal graphical model on a tree is $1/\Lambda(\mathcal{L})$ times the product, over the edges, of the bivariate exponent measure densities divided by the univariate ones $y_i^{-2}$ and $y_j^{-2}$ at the ends of the edge, times $\prod_i y_i^{-2}$.

Let $d \ge 2$, $V = \{1, \dots, d\}$ and $\mathcal{L} = \{y \in [0, \infty)^d : \|y\|_\infty > 1\}$, and let $T = (V, E)$ be a tree, a connected graph without cycles. Let $Y$ follow a [multivariate Pareto distribution](multivariate-pareto-distribution.md) whose exponent measure $\Lambda$ is absolutely continuous. Suppose that $Y$ has a positive continuous density $f_Y$ on $\mathcal{L}$ and is an [extremal graphical model](extremal-conditional-independence.md) on $T$. Use the [pointwise exponent measure density](exponent-measure-density.md) $\lambda$ associated with $f_Y$ and its bivariate marginals $\lambda_{ij} = \lambda_{\{i, j\}}$. Then

$$
f_Y(y) = \frac{1}{\Lambda(\mathcal{L})} \prod_{\{i, j\} \in E} \frac{\lambda_{ij}(y_i, y_j)}{y_i^{-2} \, y_j^{-2}} \prod_{i \in V} y_i^{-2}
$$

for every $y \in \mathcal{L}$ with all coordinates positive.

## Depends on

- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md)
- [Extremal conditional independence and extremal graphical models](extremal-conditional-independence.md)
- [Exponent measure density and its marginals](exponent-measure-density.md)
- [Finite simple graph](../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Integrating against a Radon–Nikodym derivative](../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/lintegral-rn-deriv-mul.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Extremal Hammersley–Clifford factorization theorem](extremal-hammersley-clifford-theorem.md)
- [Homogeneity and normalisation of exponent measure densities](exponent-measure-density-homogeneity.md)
- [Markov properties of positive densities on decomposable graphs](markov-properties-of-positive-densities.md)

## Sources

- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), 871–932, [DOI:10.1111/rssb.12355](https://doi.org/10.1111/rssb.12355); locators from the authors' version [arXiv:1812.01734v2](https://arxiv.org/abs/1812.01734v2): Section 4.1, Eq. (23), p. 11, which the source obtains from Theorem 1 and writes on $\mathcal{L}$; its factors $y_i^{-2}$ need positive coordinates. The source writes $\Lambda(\mathbf{1})$ for $\Lambda(\mathcal{L})$.
- S. Engelke and J. Ivanovs, *Sparse structures for multivariate extremes*, Annual Review of Statistics and Its Application 8 (2021), 241–270, [DOI:10.1146/annurev-statistics-040620-041554](https://doi.org/10.1146/annurev-statistics-040620-041554); read in [arXiv:2004.12182v2](https://arxiv.org/abs/2004.12182v2), Section 6.2.2, Eq. (31).
