# Pattern-free graph classes

Let $\mathcal C$ be a class of simple undirected graphs. In a unary expansion
of a member $G$, a quantifier-free formula $\theta(x,y)$ defines a simple graph
on $V(G)$ by joining distinct $u,v$ when $\theta(u,v)$ or $\theta(v,u)$ holds.
Expansions may add unary predicates and constants.

The class is *pattern-free* if for each integer $r\ge 1$, each unary expansion
of the class and each such formula there is an integer $n\ge 1$ such that none
of the defined graphs contains the exact $r$-subdivision of $K_n$ as an induced
subgraph. This subdivision replaces each edge of the complete graph on $n$
vertices by a path with $r$ new internal vertices, all distinct across paths.

## Depends on

- [Subdivision of a graph with $H=K_n$ and $k=r+1$](../../../extremal-graph-theory/turan-problems-for-bipartite-graphs/tur-n-numbers-of-bipartite-graphs/subdivision.md)
- [Stable, dependent, monadically stable and monadically dependent classes](../monadically-stable-and-monadically-dependent-classes.md)

## Proof depends on

None.

## Sources

- Gajarský et al., [*Flipper games for monadically stable graph classes*](https://arxiv.org/pdf/2301.13735v2), full version, §6, Definition 2, p. 26.
- Gajarský et al., [*Flipper Games for Monadically Stable Graph Classes*](https://doi.org/10.4230/LIPIcs.ICALP.2023.128), ICALP 2023, §1, forbidden patterns and Theorem 5(3), p. 128:5.
