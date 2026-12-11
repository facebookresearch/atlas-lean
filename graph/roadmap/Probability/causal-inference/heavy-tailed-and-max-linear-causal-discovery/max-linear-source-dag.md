# Source DAG of a possible max-linear context

For a recursive max-linear network $X=C^*\odot Z$ on a finite DAG $\mathcal D=(V,E)$, the source DAG at a possible observation $X_K=x_K$ is the union of the compatible impact graphs with the redundant edges removed. The context records the values of the coordinates in $K\subseteq V$, not merely which coordinates are observed.

Use unit innovation coefficients and independent, positive atom-free innovations with full support on $(0,\infty)$. For an innovation realization $z$, the impact graph has an edge $j\to i$ between distinct vertices when $c_{ij}^*z_j$ attains $X_i$. Let $\mathcal E(g)$ be the region where the impact graph equals $g$, and consider only graphs $g$ whose regions have positive probability. Each such graph is a forest of stars: each nonroot vertex has a single parent, which is the root of its component (Theorem 3.3(b)). If $R(g)$ is the set of roots, the linear map $L_g$ from the root innovation coordinates to $X$ on $\mathcal E(g)$ has coordinate $z_i$ for a root $i$ and $c_{ij}^*z_j$ for a vertex $i$ with parent $j$.

For $x_K$ in the image of $z\mapsto (C^*\odot z)_K$ on positive $z$, keep the graphs whose regions contain some realization of $X_K=x_K$. Among those, the **compatible** graphs are the ones minimizing the rank of the linear map $z_{R(g)}\mapsto (L_g(z_{R(g)}))_K$. The context is possible when this collection is nonempty. The same definition applies at an enlarged conditioning set. In particular, "possible" does not mean that an individual exact observation has positive probability.

Let $K^*$ be the vertices $j$ for which only one value $x_j^*$ gives a possible extension of the context to $K\cup\{j\}$. For a compatible $g$, define $K^*(g)$ the same way with the extension required to be possible under $g$, meaning that $g$ is compatible with the extended context. Form the union $\mathcal I$ of the compatible graphs on $V$. Remove an edge $j\to i$ of $\mathcal I$ if either $j\in K^*$, or $i\notin K^*$ and $j\in K^*(g)$ for every compatible $g$ containing that edge. The remaining graph on $V$ is $\mathcal C(X_K=x_K)$. With no observations, use the reachability DAG convention of Section 5.1.

## Depends on

- [Recursive max-linear structural causal model](max-linear-structural-causal-model.md)
- [Kleene star max-times path-weight representation of max-linear SCMs](kleene-star-max-times-path-weights.md)
- [Conditional reachability and critical DAGs of a max-linear network](max-linear-conditional-reachability-and-critical-dags.md)

## Proof depends on

None; this is a definition.

## Sources

- C. Améndola, C. Klüppelberg, S. L. Lauritzen, and N. M. Tran, *Conditional independence in max-linear Bayesian networks*, Annals of Applied Probability 32 (2022), 1–45, [DOI:10.1214/21-AAP1670](https://doi.org/10.1214/21-AAP1670), Definition 3.1, Remark 2, Theorem 3.3(b), Definitions 3.8, 3.10 and 3.15–3.16, and the empty-context convention after Definition 5.2.
