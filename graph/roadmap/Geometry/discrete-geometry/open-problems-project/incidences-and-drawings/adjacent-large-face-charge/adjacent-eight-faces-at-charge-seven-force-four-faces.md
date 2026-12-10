# Adjacent eight-faces of first charge seven force four faces

Let $G$ be a finite simple, $2$-connected, triangle-free graph on $n>3$ vertices that admits a topological thrackle drawing. Fix a parity embedding of $G$ in the real projective plane. The size of a face is the length of its facial walk, counting repeated edge traversals. Start with charge equal to size and transfer $1/6$ across each edge that separates a face of size at least $8$ from a face of size $6$, from the larger face to the smaller one. Call the resulting charge the first charge.

Suppose two distinct faces $F$ and $F'$ of size $8$ share an edge and both have first charge $7$. Then the only faces of the embedding are $F$, $F'$ and two faces of size $6$. Both of those size-$6$ faces share edges with each of $F$ and $F'$.

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md).
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycles-cycle-lengths-and-cycle-covers/cycle-covers/cycle.md): triangle-freeness excludes cycle subgraphs of length three.
- [$k$-vertex-connected graph](../../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/vertex-connectivity/is-vertex-connected.md), with $k=2$.
- [Parity embedding in the projective plane](../projective-plane-parity-embedding.md).
- [Face size in a graph embedding](../face-size-in-a-graph-embedding.md).
- [First face charge in the thrackle edge bound](../first-face-charge-in-the-thrackle-edge-bound.md).

## Proof depends on

- [Short facial walks in a parity-embedded thrackle](../short-facial-walks-are-cycles.md).
- [Six-face neighbors of an eight-face of first charge seven](six-face-neighbors-of-an-eight-face-at-charge-seven.md).
- [Distinct six-cycles in a thrackle are vertex-disjoint](six-cycles-in-a-thrackle-are-vertex-disjoint.md).

## Expansion

Derived here, not stated by the cited sources: justify why the two edges next to the shared edge on $F'$ meet the same size-$6$ neighbors as $F$. Then show that the four boundary walks account for both sides of their edges, and justify why a set of faces closed under edge adjacency exhausts the faces in this embedding, including the noncellular case.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §2, p. 161 (size and adjacency); §3, Lemma 2 and Proposition 1, p. 162, and the first transfer and the last part of the proof of Proposition 2, p. 163.
