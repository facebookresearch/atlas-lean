# Extremal Hammersley–Clifford factorization theorem

For a multivariate Pareto distribution with a continuous positive exponent measure density $\lambda$ on $(0, \infty)^d$, the extremal Markov property on a connected decomposable graph $G$ is equivalent to the clique-separator factorization of $\lambda$.

Let $G = (V, E)$ be a connected decomposable (chordal) undirected graph on $V = \{1, \dots, d\}$ ($d \ge 2$) with maximal cliques $\mathcal{C}$ and minimal separator multiset $\mathcal{D}$ arising from a junction-tree representation of $G$. Let $Y$ follow a multivariate Pareto distribution on $\mathcal{L}$ whose exponent measure $\Lambda$ admits a continuous, strictly positive Lebesgue density $\lambda : (0, \infty)^d \to (0, \infty)$ such that every marginal exponent measure $\Lambda_U$ on a nonempty subset $U \subseteq V$ has continuous positive density $\lambda_U : (0, \infty)^{|U|} \to (0, \infty)$ (normalized with $\Lambda_U(\{y_U : y_j > 1\}) = 1$ for $j \in U$).

Then $Y$ is an extremal graphical model with respect to $G$ (satisfying $Y_A \perp_e Y_B \mid Y_C$ whenever $C$ separates $A$ from $B$ in $G$) if and only if the exponent measure density factorizes on $(0, \infty)^d$ as

$$
\lambda(y) = \frac{\prod_{C \in \mathcal{C}} \lambda_C(y_C)}{\prod_{D \in \mathcal{D}} \lambda_D(y_D)} \qquad \text{for all } y \in (0, \infty)^d.
$$

All separator denominators $\lambda_D(y_D)$ are strictly positive everywhere on $(0, \infty)^{|D|}$. In particular, for a tree $T = (V, E)$, every vertex $i \in V$ with degree $d_i \ge 1$ appears in $d_i - 1$ separators, yielding $\lambda(y) = \prod_{(i, j) \in E} \lambda_{ij}(y_i, y_j) \prod_{i \in V} y_i^{2(d_i - 1)}$.

## Depends on

- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md)
- [Extremal conditional independence and extremal graphical models](extremal-conditional-independence.md)

## Proof depends on

- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md)
- [Extremal conditional independence and extremal graphical models](extremal-conditional-independence.md)

## Expansion

Expand into four self-contained sub-results following Engelke and Hitz (2020), Section 3 and Appendix A:

1. **Product-space density of $Y^{(k)}$:** show that the Lebesgue density of $Y^{(k)} = (Y \mid Y_k > 1)$ on $\mathcal{L}^{(k)}$ is $f^{(k)}(y) = \lambda(y)$ (since $\Lambda(\{y : y_k > 1\}) = 1$) and relate marginal densities of $Y^{(k)}_U$ for $k \in U$ to $\lambda_U$.
2. **Separator-vertex reduction:** prove that if $G$ is decomposed into subgraphs $G_1, G_2$ along a complete separator $D = V_1 \cap V_2$, then choosing $k \in D$ implies $Y^{(k)}_{V_1 \setminus D} \perp Y^{(k)}_{V_2 \setminus D} \mid Y^{(k)}_D$ if and only if $\lambda(y) = \lambda_{V_1}(y_{V_1}) \lambda_{V_2}(y_{V_2}) / \lambda_D(y_D)$.
3. **Transfer to arbitrary $k \notin D$:** prove that the factorization $\lambda = \lambda_{V_1} \lambda_{V_2} / \lambda_D$ automatically forces ordinary conditional independence of $Y^{(k)}_{V_1 \setminus D}$ and $Y^{(k)}_{V_2 \setminus D}$ given $Y^{(k)}_D$ for every $k \in V \setminus D$ as well.
4. **Junction-tree induction:** induct on the number of cliques in a perfect elimination ordering of the decomposable graph $G$ to establish the full clique-separator product formula.

## Sources

- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), 871–932, [DOI:10.1111/rssb.12355](https://doi.org/10.1111/rssb.12355), Section 3 (Proposition 1), Section 4 (Theorem 1 and Eq. 23), and Appendix F.
