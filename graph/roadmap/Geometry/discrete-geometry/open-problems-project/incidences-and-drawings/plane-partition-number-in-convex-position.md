# Plane partitions of complete convex geometric graphs

Let $P$ consist of $n\ge 4$ points in convex position in the plane, with no three collinear. The minimum number of plane subgraphs partitioning the edges of the complete geometric graph on this fixed $P$ is $\lceil n/2\rceil$. Equivalently, the proper-crossing conflict graph $X(P)$ has chromatic number $\lceil n/2\rceil$.

## Depends on

- [The proper-crossing conflict graph of a complete geometric graph](proper-crossing-conflict-graph.md)
- [Sets containing a convex $n$-gon](../../part-01/convex-and-general-position-of-point-sets/has-convex-ngon.md), with the whole set in convex position.
- [Convex polygons](../../part-01/convex-and-general-position-of-point-sets/is-convex-polygon.md), for the distinction between boundary edges and diagonals and the cyclic order.

## Proof depends on

Bernhart and Kainen's Theorem 3.3 counts noncrossing diagonals per page. Their Theorem 3.4 gives the matching book embedding. Bose et al. identify the pages with plane subgraphs of a convex drawing and show that crossings depend only on its cyclic vertex order.

## Proof sketch

Of the $\binom{n}{2}$ edges, $n$ are sides of the convex hull. Within one plane class there are at most $n-3$ diagonals, since noncrossing diagonals extend to a triangulation. If the partition has $k$ classes then $k(n-3)\ge n(n-3)/2$, which gives $k\ge\lceil n/2\rceil$ for $n\ge4$.

For the upper bound, use the $\lceil n/2\rceil$ pages of a book embedding of $K_n$. Label the points of $P$ in the printing cycle's order and draw each page's edges as straight segments. This transfers the pages to the given $P$, not to a different point set: two chords cross exactly when their endpoints alternate in the cyclic order. Assign each boundary edge to just one class if necessary.

## Sources

- F. Bernhart and P. C. Kainen, [*The book thickness of a graph*](https://doi.org/10.1016/0095-8956%2879%2990021-2), J. Combin. Theory Ser. B 27 (1979), 320–331, §3, Theorems 3.3–3.4 and Fig. 1 (pp. 323–324).
- P. Bose, F. Hurtado, E. Rivera-Campo, and D. R. Wood, [*Partitions of complete geometric graphs into plane trees*](https://doi.org/10.1016/j.comgeo.2005.08.006), Computational Geometry 34 (2006), 116–125, §2, first two paragraphs and the cyclic-order observation; [author copy](https://dccg.upc.edu/people/ferran/GeometricTreePartitionRevisedFinal.pdf).
