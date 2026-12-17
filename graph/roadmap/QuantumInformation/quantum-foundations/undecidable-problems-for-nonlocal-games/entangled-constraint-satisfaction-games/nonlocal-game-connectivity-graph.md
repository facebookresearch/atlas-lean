# The connectivity graph of a two-player game

Let $I$ be the nonempty finite question set of a two-player game, and let $\mu:I\times I\to[0,1]$ be its joint question distribution, with the first coordinate sent to the first player. The connectivity graph is the finite simple bipartite graph whose left vertices are a tagged copy of the questions $i$ with $\sum_{j\in I}\mu(i,j)>0$ and whose right vertices are a separately tagged copy of the questions $j$ with $\sum_{i\in I}\mu(i,j)>0$. There is one edge between the left copy of $i$ and the right copy of $j$ exactly when $\mu(i,j)>0$.

## Depends on

- [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)

## Proof depends on

None.

## Sources

- E. Culf, K. Mastel, C. Paddock, and T. Spirig, "The quantum smooth label cover problem is undecidable", ICALP 2026, LIPIcs 374, article 71, doi:10.4230/LIPIcs.ICALP.2026.71; arXiv:2510.03477v3, Section 3.1, Definition 14, p. 14.
