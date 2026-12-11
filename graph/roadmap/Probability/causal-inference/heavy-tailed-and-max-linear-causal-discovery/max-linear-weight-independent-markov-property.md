# Weight-independent Markov property of a max-linear network

In the conditional reachability DAG of a finite directed acyclic graph, $*$-separation of $I$ and $J$ by $K$ implies $X_I\perp X_J\mid X_K$ for every max-linear network whose coefficient support is contained in the original graph.

Let $\mathcal D=(V,E)$ be a finite DAG and let $I,J,K\subseteq V$ be pairwise disjoint. Suppose that no $*$-connecting path joins $I$ to $J$ relative to $K$ in the conditional reachability DAG $\mathcal D_K^*$. Let $C=(c_{ij})$ be any nonnegative matrix of edge coefficients with zero diagonal and $c_{ij}=0$ when $j\to i$ is not an edge of $\mathcal D$; a coefficient on an allowed edge may also be zero. Use unit innovation coefficients and let $X=C^*\odot Z$, where the innovations are mutually independent, positive and atom-free with full support on $(0,\infty)$. Then $X_I$ and $X_J$ are conditionally independent given $X_K$, meaning that their conditional joint law almost surely factors as the product of the conditional marginals. When $K=\varnothing$ the conclusion is ordinary independence.

## Depends on

- [Recursive max-linear structural causal model](max-linear-structural-causal-model.md)
- [Star separation in a derived DAG](max-linear-star-separation.md)
- [Regular conditional distribution](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/regular-conditional-distribution.md)

## Proof depends on

- [Hierarchy of separation criteria for a max-linear network](max-linear-separation-hierarchy.md): the critical DAG of the positive support of $C$ is contained in the conditional reachability DAG of that support, and every path in the support is a path in $\mathcal D$.
- [Critical separation implies max-linear conditional independence](max-linear-extremal-markov-properties.md)

## Sources

- C. Améndola, C. Klüppelberg, S. L. Lauritzen, and N. M. Tran, *Conditional independence in max-linear Bayesian networks*, Annals of Applied Probability 32 (2022), 1–45, [DOI:10.1214/21-AAP1670](https://doi.org/10.1214/21-AAP1670), Theorem 5.15.
