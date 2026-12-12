# Length parity of closed walks in a parity embedding

Let $G$ be a finite simple connected graph with a [parity embedding](../projective-plane-parity-embedding.md)
in the real projective plane. This is a crossing-free embedding in which
odd cycles reverse local orientation and even cycles preserve it. Here a
[cycle](../../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md)
is a closed walk of length at least three with no repeated vertex apart from
its initial and final vertex. Choose local orientations at the vertices as
in a [rotation scheme](../facial-corners-in-a-rotation-scheme.md). An edge is
*twisted* if transporting the local orientation along it changes the
orientation relative to the one chosen at the other end.

A closed walk is a sequence $v_0,\ldots,v_m$ of vertices with consecutive
vertices adjacent and $v_m=v_0$. For any such walk, including $m=0$, the
number of traversals of twisted edges is congruent to $m$ modulo two. Both
counts include repetitions of edges; the walk need not be a cycle.

## Depends on

- [Parity embedding in the projective plane](../projective-plane-parity-embedding.md)
- [Facial corners in a rotation scheme](../facial-corners-in-a-rotation-scheme.md)
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md)

## Proof depends on

- [Even edge-sign count on closed walks from even edge-sign count on cycles](../../../../../GraphTheory/social-networks/balance-of-signed-graphs/even-count-p-of-forall-is-cycle.md), applied with the sign marking untwisted edges.

## Sources

- G. Cairns and Y. Nikolayevsky, [*Generalized Thrackle Drawings of Non-bipartite Graphs*](https://doi.org/10.1007/s00454-008-9095-5), *Discrete & Computational Geometry* 41 (2009), Definition 1 and §2, Lemma 1 and Remark 2 (orientation and cycle parity), and §8 (length parity on closed walks).
- M. N. Ellingham, “Construction Techniques for Graph Embeddings,” *2014 PhD Summer School in Discrete Mathematics*, Famnit Lectures 3 (2014), [viewer p. 18](https://www.hippocampus.si/ISBN/978-961-6832-93-9/files/basic-html/page18.html), “Rotation schemes” (side reversal is counted by twisted traversals).
- F. Harary, [“On the notion of balance of a signed graph”](https://doi.org/10.1307/mmj/1028989917), *Michigan Mathematical Journal* 2 (1953), 143–146 (passing from cycles to closed walks in a balanced signing).
