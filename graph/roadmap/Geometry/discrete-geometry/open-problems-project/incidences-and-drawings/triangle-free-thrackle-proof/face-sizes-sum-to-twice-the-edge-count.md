# The face sizes of the parity embedding sum to twice the number of edges

Let $G$ be a finite simple, $2$-connected, triangle-free graph on $n>3$ vertices that admits a topological thrackle drawing. Suppose $G$ has $m>1.3984(n-1)$ edges. Fix a parity embedding of $G$ in the real projective plane. Exclude the case where $G$ has $12$ vertices and $14$ edges. Let $d(F)$ be the size of a face $F$ of the embedding, the length of its facial walk counted with multiplicity. Then

$$
\sum_F d(F) = 2m,
$$

the sum running over the faces of the embedding.

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md)
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md)
- [$k$-vertex-connected graph](../../../../../GraphTheory/paths-cycles-connectivity/vertex-connectivity/is-vertex-connected.md), with $k=2$
- [Parity embedding in the projective plane](../projective-plane-parity-embedding.md)
- [Face size in a graph embedding](../face-size-in-a-graph-embedding.md)

## Proof depends on

This is the count of edge sides: the source states the identity without a proof.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §2, terminology of facial walks and face size, p. 161, and §3, the initial charge $d(F)$ on each face and the total charge $\sum_F d(F)=2e$ in the last discharging step of the proof of Lemma 2, p. 163.
