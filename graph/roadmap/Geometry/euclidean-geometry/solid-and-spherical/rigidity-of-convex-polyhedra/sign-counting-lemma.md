# Sign counting lemma for plane graphs

Let $G$ be a finite simple graph drawn in $\mathbb{R}^2$ as a straight-line plane graph: distinct vertices are distinct points, each edge is the closed segment between its endpoints, and two edges meet only in common endpoints. Label every edge with $+$, $-$ or $0$. For a vertex $v$, list the edges at $v$ in the angular order around $v$, ignore those labelled $0$, and let $m_v$ be the number of cyclically consecutive pairs with different signs. If at every vertex $v$ either all edges at $v$ are labelled $0$ or $m_v \ge 4$, then every edge is labelled $0$.

For a component $H$ of the graph formed by the nonzero edges, counting sign changes around the faces of $H$ gives at most $4\lvert E(H) \rvert - 4\lvert F(H) \rvert = 4\lvert V(H) \rvert - 8$, while the hypothesis gives at least $4\lvert V(H) \rvert$.

## Depends on

- [Straight-line planar graph](../../../../GraphTheory/planar-graphs-and-minors/graph-drawing-and-crossing-numbers/straight-line-planar-drawings/is-planar.md): straight-line plane drawings of a simple graph.

## Proof depends on

- [Euler's formula for connected plane graphs](../../../../GraphTheory/planar-graphs-and-minors/euler-s-formula-for-connected-plane-graphs.md): $\lvert V(H) \rvert - \lvert E(H) \rvert + \lvert F(H) \rvert = 2$ for each component $H$ of the subgraph of nonzero edges.

## Sources

- I. Pak, *Lectures on Discrete and Polyhedral Geometry*, <https://www.math.ucla.edu/~pak/geompol8.pdf>, the straight-line case of Lemma 26.5 (Sign counting lemma), for plane simple graphs with the outer face included, and the counting argument of §26.3 that precedes it.
