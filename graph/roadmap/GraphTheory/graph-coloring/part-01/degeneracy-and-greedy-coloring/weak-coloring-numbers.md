# Weak coloring numbers

Let $G$ be a finite simple graph and let $r\ge 1$ be an integer. Fix a total order $<$ on $V(G)$. A vertex $w$ is *weakly $r$-reachable* from a vertex $v$ if some path of $G$ of length at most $r$ joins $v$ to $w$ and $w$ is the $<$-least vertex on that path. The *$r$-weak coloring number* $\operatorname{wcol}_r(G)$ is the least natural number $k$ such that some total order on $V(G)$ gives every vertex $v$ at most $k$ weakly $r$-reachable vertices $w$ with $w<v$; the vertex $v$ itself is not counted. For a class $\mathcal C$ of graphs, $\operatorname{wcol}_r(\mathcal C)$ is the supremum of $\operatorname{wcol}_r(G)$ over $G\in\mathcal C$, and it is $\infty$ when that supremum is not finite.

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, published in FOCS 2023, pp. 663–700 (as cited on main at `GraphTheory/graph-families-and-operations/logical-structure-of-graph-classes/flip-width.md`); read in arXiv:2302.00352v3. In the numbering of arXiv v3: §3.2, p. 14, the definition of the weak coloring numbers, introduced there as generalizations of degeneracy to higher radii; §3.1, p. 13, the supremum convention for a class.
