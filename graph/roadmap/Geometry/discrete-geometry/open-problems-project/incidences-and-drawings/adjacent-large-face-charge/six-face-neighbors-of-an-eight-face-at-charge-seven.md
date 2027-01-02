# Six-face neighbors of an eight-face of first charge seven

Let $G$ be a finite simple, $2$-connected, triangle-free graph on $n>3$ vertices that admits a topological thrackle drawing. Fix a parity embedding of $G$ in the real projective plane. The size of a face is the length of its facial walk, counting repeated edge traversals. Start with charge equal to size and transfer $1/6$ across each edge that separates a face of size at least $8$ from a face of size $6$, from the larger face to the smaller one. Call the resulting charge the first charge.

If a face $F$ of size $8$ has first charge $7$, exactly two faces of size $6$ share edges with it. The numbers of shared edges are either $3$ and $3$ or $2$ and $4$, in either order. Every other face of size $8$ that shares an edge with $F$ shares with it an edge $uv$ both of whose endpoints are incident to faces of size $6$.

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md).
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycles-cycle-lengths-and-cycle-covers/cycle-covers/cycle.md): triangle-freeness excludes cycle subgraphs of length three.
- [$k$-vertex-connected graph](../../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/vertex-connectivity/is-vertex-connected.md), with $k=2$.
- [Parity embedding in the projective plane](../projective-plane-parity-embedding.md).
- [Face size in a graph embedding](../face-size-in-a-graph-embedding.md).
- [First face charge in the thrackle edge bound](../first-face-charge-in-the-thrackle-edge-bound.md).

## Proof depends on

- [Short facial walks in a parity-embedded thrackle](../short-facial-walks-are-cycles.md): these facial walks are cycles.
- [Distinct six-cycles in a thrackle are vertex-disjoint](six-cycles-in-a-thrackle-are-vertex-disjoint.md).

## Expansion

Record the exclusion of a $4$-cycle (Lovász, Pach and Szegedy, Lemma 2.1(i)).

Derived here, not stated by the cited sources: justify why the size-$6$ faces used in the count cannot have the same boundary cycle; count the runs of edges next to size-$6$ faces on the size-$8$ boundary. Distinguish the edge count for a single neighbor from the distribution among distinct neighbors.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §2, p. 161 (size and adjacency); §3, Lemma 2 and Proposition 1, p. 162, and the first transfer and the first part of the proof of Proposition 2, p. 163.
- L. Lovász, J. Pach and M. Szegedy, [*On Conway's Thrackle Conjecture*](https://doi.org/10.1007/PL00009322), *Discrete & Computational Geometry* 18 (1997), §2, Lemma 2.1(i), p. 371.
