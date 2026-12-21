# Adjacent large faces cannot both have first charge seven

Let $G$ be a $2$-connected, triangle-free finite simple graph on $n>3$ vertices with a topological thrackle drawing. Fix a parity embedding of $G$ in the real projective plane and assign each face its first charge. Unless $G$ has $12$ vertices and $14$ edges, two distinct faces of size at least $8$ sharing an edge cannot both have first charge exactly $7$.

## Depends on

- [Topological thrackle drawing](topological-thrackle-drawing.md).
- [Cycles in a graph](../../../../GraphTheory/paths-cycles-connectivity/cycles-cycle-lengths-and-cycle-covers/cycle-covers/cycle.md): triangle-freeness excludes cycle subgraphs of length three.
- [$k$-vertex-connected graph](../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/vertex-connectivity/is-vertex-connected.md), with $k=2$.
- [Parity embedding in the projective plane](projective-plane-parity-embedding.md).
- [Face size in a graph embedding](face-size-in-a-graph-embedding.md).
- [First face charge in the thrackle edge bound](first-face-charge-in-the-thrackle-edge-bound.md).

## Proof depends on

- [Short facial walks in a parity-embedded thrackle](short-facial-walks-are-cycles.md): the proof treats the short facial walks as cycles.

## Expansion

Record the forbidden configurations used by the proof (a $4$-cycle and two $6$-cycles sharing a vertex). Separate the shared-edge configurations of the size-$6$ and size-$8$ faces and the step identifying the exceptional graph by its vertex and edge counts.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §3, Proposition 2 and its proof, p. 163. The setting is the triangle-free thrackle in Lemma 2, after the $2$-connectivity reduction and choice of embedding on p. 162.
