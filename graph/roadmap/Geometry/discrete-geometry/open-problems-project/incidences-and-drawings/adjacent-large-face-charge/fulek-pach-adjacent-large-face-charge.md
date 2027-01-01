# Adjacent large faces of first charge seven force the exceptional counts

Let $G$ be a finite simple, $2$-connected, triangle-free graph on $n>3$ vertices that admits a topological thrackle drawing. Fix a parity embedding of $G$ in the real projective plane. The size of a face is the length of its facial walk, counting repeated edge traversals. Start with charge equal to size and transfer $1/6$ across each edge that separates a face of size at least $8$ from a face of size $6$, from the larger face to the smaller one. Call the resulting charge the first charge.

If two distinct faces of size at least $8$ share an edge and both have first charge exactly $7$, then $G$ has $12$ vertices and $14$ edges.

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
- [Adjacent eight-faces of first charge seven force four faces](adjacent-eight-faces-at-charge-seven-force-four-faces.md).
- [Distinct six-cycles in a thrackle are vertex-disjoint](six-cycles-in-a-thrackle-are-vertex-disjoint.md).

## Expansion

Derived here, not stated by the cited sources: use the number of possible outgoing transfers to reduce a face of size at least $8$ and first charge $7$ to size exactly $8$. Once the four faces have been identified, count the edges by their two sides and count the vertices using the two disjoint size-$6$ boundaries and the endpoints of the edges shared by the size-$8$ faces. Justify why this accounts for every vertex; the projective-plane Euler inequality alone does not give the vertex count.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §2, p. 161 (size and adjacency), and §3, Proposition 2 and its proof, p. 163. The setting is the triangle-free thrackle in Lemma 2, after the $2$-connectivity reduction and choice of embedding on p. 162.
