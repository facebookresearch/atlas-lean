# Rounding projection-valued measurements on a spectral expander

**Lemma (Culf, Mastel, Paddock and Spirig, Corollary 23).** Let $G=(V,E)$ be a connected $d$-regular graph on $n$ vertices, with $d>0$ and second-largest adjacency eigenvalue at most $d(1-\lambda)$ for some $\lambda>0$. Let $M$ be a finite-dimensional von Neumann algebra with a tracial state $\tau$, and write $\|T\|_\tau^2=\tau(T^*T)$ for $T\in M$. At each vertex $u\in V$, let $(A_i^u)_{i=1}^k$ be a projection-valued measurement in $M$: a family of pairwise orthogonal projections that sum to the identity, with $k$ the common number of outcomes.

If for some $\varepsilon\ge 0$ the disagreement averaged over undirected edges obeys

$$
\frac{2}{nd}\sum_{\{u,v\}\in E}\sum_{i=1}^k\|A_i^u-A_i^v\|_\tau^2\le\varepsilon,
$$

then there is a single projection-valued measurement $(P_i)_{i=1}^k$ in $M$ such that

$$
\frac{1}{n}\sum_{u\in V}\sum_{i=1}^k\|A_i^u-P_i\|_\tau^2\le\frac{5\varepsilon}{\lambda}.
$$

## Depends on

- [Spectral expanders and expander families](../../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/explicit-and-random-expander-constructions/spectral-expanders-and-expander-families.md)
- [Tracial von Neumann algebras](tracial-von-neumann-algebras.md)

## Sources

- E. Culf, K. Mastel, C. Paddock and T. Spirig, “The quantum smooth label cover problem is undecidable,” *ICALP 2026*, LIPIcs 374, article 71, <https://doi.org/10.4230/LIPIcs.ICALP.2026.71>: Section 4, Definition 19, p. 71:17, and Corollary 23, p. 71:18.
