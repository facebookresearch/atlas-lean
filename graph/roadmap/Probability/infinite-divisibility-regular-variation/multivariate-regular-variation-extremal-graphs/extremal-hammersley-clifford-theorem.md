# Extremal Hammersley–Clifford factorization theorem

For a multivariate Pareto vector with a positive continuous density and a decomposable graph $G$, the pairwise and global extremal Markov properties relative to $G$ are equivalent and force $G$ to be connected, and they are equivalent to a factorization of the density over the cliques and separators of $G$ into marginals of the exponent measure density.

Let $d \ge 2$, $V = \{1, \dots, d\}$ and $\mathcal{L} = \{y \in [0, \infty)^d : \|y\|_\infty > 1\}$. Let $Y$ follow a [multivariate Pareto distribution](multivariate-pareto-distribution.md) whose exponent measure $\Lambda$ is absolutely continuous, and suppose that $Y$ has a positive continuous density $f_Y$ on $\mathcal{L}$. Use the [pointwise exponent measure density](exponent-measure-density.md) $\lambda$ associated with $f_Y$ and its marginals $\lambda_I$. For $k \in V$, let $Y^{(k)}$ be $Y$ conditioned on $\{Y_k > 1\}$. Let $G = (V, E)$ be a [decomposable graph](decomposable-graph-running-intersection.md), and write $\perp_e$ for [extremal conditional independence](extremal-conditional-independence.md).

- $Y$ satisfies the **pairwise Markov property** relative to $G$ if $Y_i \perp_e Y_j \mid Y_{V \setminus \{i, j\}}$ for all distinct non-adjacent $i, j \in V$, that is, if $Y$ is an extremal graphical model on $G$.
- $Y$ satisfies the **global Markov property** relative to $G$ if $Y_A \perp_e Y_C \mid Y_B$ for all pairwise disjoint $A, B, C \subseteq V$ with $A$ and $C$ nonempty such that $B$ separates $A$ from $C$ in $G$; equivalently, if for every $k \in V$ and all such $A$, $B$ and $C$, $Y^{(k)}_A$ and $Y^{(k)}_C$ are conditionally independent given $Y^{(k)}_B$.

Then:

1. $Y$ satisfies the pairwise Markov property relative to $G$ if and only if it satisfies the global Markov property relative to $G$, and in that case $G$ is connected.
2. Let $G$ be connected, let $C_1, \dots, C_m$ be an ordering of its cliques with the running intersection property, and let $D_2, \dots, D_m$ be its nonempty separators. Then the Markov properties in item 1 are also equivalent to the factorization

    $$
    f_Y(y) = \frac{1}{\Lambda(\mathcal{L})} \, \frac{\prod_{i = 1}^{m} \lambda_{C_i}(y_{C_i})}{\prod_{i = 2}^{m} \lambda_{D_i}(y_{D_i})} \qquad \text{for all } y \in \mathcal{L} \cap (0,\infty)^d,
    $$

    in which, for every nonempty $I \subseteq V$, the marginal $\lambda_I$ is finite, positive, continuous and homogeneous of order $-(|I| + 1)$ on $[0,\infty)^{|I|}\setminus\{0\}$. The empty product of separator factors is $1$.

## Depends on

- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md)
- [Extremal conditional independence and extremal graphical models](extremal-conditional-independence.md)
- [Exponent measure density and its marginals](exponent-measure-density.md)
- [Decomposable graphs and running-intersection orderings of cliques](decomposable-graph-running-intersection.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Regular conditional distribution (measure-valued family)](../../foundations/regular-conditional-distributions/regular-conditional-distribution.md)
- [Independence of σ-fields, random variables and events](../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Integrating against a Radon–Nikodym derivative](../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/lintegral-rn-deriv-mul.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Extremal conditional independence as a factorization of the exponent measure density](extremal-conditional-independence-factorization.md)
- [No independence between complementary blocks of a single-exceedance vector](no-extremal-independence-under-positive-density.md)
- [Densities of the single-exceedance vectors](single-exceedance-density.md)
- [Homogeneity and normalisation of exponent measure densities](exponent-measure-density-homogeneity.md)
- [Markov properties of positive densities on decomposable graphs](markov-properties-of-positive-densities.md)

## Sources

- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), 871–932, [DOI:10.1111/rssb.12355](https://doi.org/10.1111/rssb.12355); locators from the authors' version [arXiv:1812.01734v2](https://arxiv.org/abs/1812.01734v2): Section 4, Eq. (20), Definition 2 and Theorem 1, p. 9, with the cliques and separators of Appendix A, Definition 3 and Eq. (44), pp. 25–26; proof in Appendix F, pp. 29–30. The source writes $\Lambda(\mathbf{1})$ for $\Lambda(\mathcal{L})$ and defines the global Markov property, like the pairwise one, through the vectors $Y^k$.
- S. Engelke and J. Ivanovs, *Sparse structures for multivariate extremes*, Annual Review of Statistics and Its Application 8 (2021), 241–270, [DOI:10.1146/annurev-statistics-040620-041554](https://doi.org/10.1146/annurev-statistics-040620-041554); read in [arXiv:2004.12182v2](https://arxiv.org/abs/2004.12182v2), Section 6.2.1, Eq. (29): the equivalence of the pairwise Markov property and the factorization, and the connectedness of $G$.
