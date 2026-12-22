# Extremal conditional independence and extremal graphical models

Extremal conditional independence $Y_A \perp_e Y_B \mid Y_C$ for a multivariate Pareto vector $Y$ requires ordinary conditional independence of $Y^{(k)}_A$ and $Y^{(k)}_B$ given $Y^{(k)}_C$ for every coordinate exceedance $Y^{(k)} = (Y \mid Y_k > 1)$, defining graphical models on the non-product space $\mathcal{L}$.

Let $Y$ follow a $d$-dimensional multivariate Pareto distribution on $\mathcal{L} = \{y \in [0, \infty)^d : \|y\|_\infty > 1\}$ with index set $V = \{1, \dots, d\}$, and for each $k \in V$ let $Y^{(k)}$ denote the conditioned random vector $(Y \mid Y_k > 1)$ supported on the product half-space $\mathcal{L}^{(k)} = \{y \in [0, \infty)^d : y_k > 1\}$. Because the support $\mathcal{L}$ is not a Cartesian product, ordinary conditional independence on $\mathcal{L}$ is replaced by simultaneous conditional independence across all product half-spaces $\mathcal{L}^{(k)}$.

For pairwise disjoint subsets $A, B, C \subseteq V$ with $A$ and $B$ nonempty, $Y_A$ is **extremally conditionally independent** of $Y_B$ given $Y_C$, denoted

$$
Y_A \perp_e Y_B \mid Y_C,
$$

if for every $k \in V$ the conditioned vector $Y^{(k)}$ satisfies ordinary conditional independence

$$
Y^{(k)}_A \perp Y^{(k)}_B \mid Y^{(k)}_C
$$

(understood as unconditional independence $Y^{(k)}_A \perp Y^{(k)}_B$ when $C = \emptyset$).

Given an undirected graph $G = (V, E)$, the multivariate Pareto vector $Y$ is an **extremal graphical model** on $G$ if it satisfies the pairwise extremal Markov property: for every pair of distinct non-adjacent vertices $(i, j) \notin E$,

$$
Y_i \perp_e Y_j \mid Y_{V \setminus \{i, j\}}.
$$

When $Y$ admits a strictly positive continuous exponent measure density $\lambda$ on $(0, \infty)^d$, unconditional extremal independence $Y_A \perp_e Y_B$ ($C = \emptyset$) cannot hold for any partition $V = A \cup B$ with $A, B$ nonempty (Engelke and Hitz 2020, Section 3.1), so every extremal graphical model with a positive density must be defined on a connected graph $G$.

## Depends on

- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md)
- [Regular conditional distribution](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/regular-conditional-distribution.md)
- [Independence of sigma-fields](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md)

## Sources

- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), 871–932, [DOI:10.1111/rssb.12355](https://doi.org/10.1111/rssb.12355), Section 3.1 and authors' reply (Definition 5).
- F. Röttger, S. Engelke, and P. Zwiernik, *Total positivity in multivariate extremes*, Annals of Statistics 51 (2023), 962–1004, [DOI:10.1214/23-AOS2272](https://doi.org/10.1214/23-AOS2272), Section 2.4, Definition 1.
