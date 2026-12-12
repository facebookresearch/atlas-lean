# A line separates the two stars of a plane double star

Let $P$ be a finite plane point set in general position, and let a line $L$ avoid $P$. Choose sites $u,v$ in the two different open half-planes of $L$. Form $T(P,L,u,v)$ from the edge $uv$ and the edges from each of $u,v$ to all the other sites in its own half-plane. Then $T(P,L,u,v)$ is a plane spanning tree with at most two non-leaf vertices. Its distinguished edge $uv$ is the only one meeting $L$; it is called the root edge of this double star, even if one of the two stars has no leaves.

## Depends on

- [The proper-crossing conflict graph of a complete geometric graph](../proper-crossing-conflict-graph.md), for the drawing and the meaning of plane.
- Trees, stars, and the open half-planes of a line.

## Proof depends on

- The two stars have disjoint vertex sets and are joined by the single root edge, giving a connected acyclic graph on all of $P$. The non-root edges lie in their own open half-planes, so edges from opposite sides cannot cross. The root shares its endpoint on each side with all star edges on that side; general position rules out any overlap beyond that endpoint.

## Sources

- P. Bose, F. Hurtado, E. Rivera-Campo, and D. R. Wood, [*Partitions of complete geometric graphs into plane trees*](https://doi.org/10.1016/j.comgeo.2005.08.006), *Computational Geometry* 34 (2006), 116–125. Lemma 10 and Figure 6 ([author copy](https://dccg.upc.edu/people/ferran/GeometricTreePartitionRevisedFinal.pdf), p. 10).
