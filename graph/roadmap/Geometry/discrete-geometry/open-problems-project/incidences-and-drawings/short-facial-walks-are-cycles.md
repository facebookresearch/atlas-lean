# Short facial walks in a parity-embedded thrackle

Let $G$ be a $2$-connected, triangle-free finite simple graph with a topological thrackle drawing. In a parity embedding of $G$ in the real projective plane, the facial walk of every face of size at most $8$ is a cycle: it has no repeated vertex apart from the return to its starting vertex.

## Depends on

- [Topological thrackle drawing](topological-thrackle-drawing.md).
- [Parity embedding in the projective plane](projective-plane-parity-embedding.md).
- [Face size in a graph embedding](face-size-in-a-graph-embedding.md).
- [$k$-vertex-connected graph](../../../../GraphTheory/paths-cycles-connectivity/vertex-connectivity/is-vertex-connected.md), with $k=2$.
- [Cycles in a graph](../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md): triangle-freeness excludes cycle subgraphs of length three, and the conclusion requires the facial walk to be a cycle.

## Proof depends on

- [The minimum degree in a two-vertex-connected graph](../../../../GraphTheory/paths-cycles-connectivity/vertex-connectivity/two-le-degree.md) and [facial corners in a rotation scheme](facial-corners-in-a-rotation-scheme.md): the two ends at each turn are distinct, including the turn back to the first edge.
- [A thrackleable graph contains no four-cycle](thrackles-have-no-four-cycle.md): together with triangle-freeness this excludes cycles shorter than five.
- [A nonbacktracking closed walk contains a cycle](nonbacktracking-closed-walk-contains-cycle.md): cutting at two occurrences of a repeated vertex would give two nonempty closed pieces with no interior reversal. The cycles in the two pieces need not be disjoint.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §2, p. 161, and §3, Proposition 1 in the proof of Lemma 2, p. 162. Triangle-freeness is the hypothesis of Lemma 2 on p. 162.
- Fulek and Pach, [authors' unrefereed version, arXiv:1708.08037v1](https://arxiv.org/pdf/1708.08037v1), §5, “Omitted proofs,” proof of Proposition 1, pp. 8–9, for their case analysis.
- L. Lovász, J. Pach, and M. Szegedy, [*On Conway's Thrackle Conjecture*](https://doi.org/10.1007/PL00009322), *Discrete & Computational Geometry* 18 (1997), 369–376, §2, Lemma 2.1(i), p. 371, for the exclusion of four-cycles.
