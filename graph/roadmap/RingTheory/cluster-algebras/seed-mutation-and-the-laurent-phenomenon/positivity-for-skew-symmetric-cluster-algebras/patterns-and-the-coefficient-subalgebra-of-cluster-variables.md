# Patterns and the coefficient subalgebra of cluster variables

Fix a positive integer $N$, a coefficient semifield $\mathbb P$ and an ambient field $\mathcal F$ with a fixed embedding of $\operatorname{Frac}(\mathbb Z[\mathbb P])$. Let $\mathbb T_N$ be an undirected tree whose edges carry labels in $\{1,\ldots,N\}$. At each vertex, the labels give a bijection from its incident edges to $\{1,\ldots,N\}$. For $N=1$ take two vertices joined by one edge.

A **seed pattern** assigns to each vertex $t$ of $\mathbb T_N$ a labeled seed

$$
(\mathbf x_t,\mathbf y_t,B_t),\qquad \mathbf x_t=(x_{1;t},\ldots,x_{N;t}),
$$

of rank $N$ over $\mathbb P$ in this common field. Whenever $t$ and $t'$ are joined by an edge labeled $k$, the seed at $t'$ is the mutation in direction $k$ of the seed at $t$. The assignment need not be injective.

The **cluster variables** are the entries $x_{i;t}$ for all $1\le i\le N$ and all vertices $t$. The **cluster algebra** of the pattern is

$$
\mathcal A=\mathbb Z[\mathbb P]\bigl[x_{i;t}:1\le i\le N,\ t\in V(\mathbb T_N)\bigr]\subseteq\mathcal F,
$$

where $V(\mathbb T_N)$ is the vertex set. This is the smallest subalgebra containing every cluster variable over the image of the group ring $\mathbb Z[\mathbb P]$, not over its field of fractions.

## Depends on

- [Tree (undirected simple graph)](../../../../GraphTheory/paths-cycles-connectivity/trees/tree.md)
- [Labeled seed data over a coefficient semifield](labeled-seed-data-over-a-coefficient-semifield.md)
- [Mutation of a labeled seed with coefficients](mutation-of-a-labeled-seed-with-coefficients.md)

## Proof depends on

None.

## Sources

- Kyungyong Lee and Ralf Schiffler, [*Positivity for cluster algebras*](https://doi.org/10.4007/annals.2015.182.1.2), *Ann. of Math.* (2) **182** (2015), no. 1, 73–125. Locators refer to [arXiv:1306.2415v3](https://arxiv.org/pdf/1306.2415v3) (11 October 2014), §2, Definitions 2.1–2.4, pp. 4–5, in particular equations (5)–(6) for patterns and variables (not read; unverified).
