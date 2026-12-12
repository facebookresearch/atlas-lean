# The retained charge for faces of size at least nine

Let $G$ be a finite simple, $2$-connected, triangle-free graph on $n>3$ vertices with a topological thrackle drawing, and fix a parity embedding of $G$ in the real projective plane. Exclude the case where $G$ has $12$ vertices and $14$ edges.

A face of size $d\ge 9$ is eligible to donate in the $1/24$ step. If $b$ of its edges separate it from faces of size $6$, it makes at most $d-b$ outgoing transfers. Before any incoming transfers are counted, it retains at least $d-d/6\ge 7+1/2$.

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md).
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md), for triangle-freeness.
- [$k$-vertex-connected graph](../../../../../GraphTheory/paths-cycles-connectivity/vertex-connectivity/is-vertex-connected.md), with $k=2$.
- [Parity embedding in the projective plane](../projective-plane-parity-embedding.md).
- [Face size in a graph embedding](../face-size-in-a-graph-embedding.md).
- [First face charge in the thrackle edge bound](../first-face-charge-in-the-thrackle-edge-bound.md).
- [The 1/24 transfer between large faces](second-face-charge.md).

## Proof depends on

- [Counting the outgoing 1/24 transfers](second-charge-neighbor-count.md): there are at most $d$ edges to $6$-faces, so the first charge is at least $d-d/6\ge 7+1/2>43/6$. This makes the face eligible. After at most $d-b$ outgoing transfers, the total subtracted over both steps is at most $b/6+(d-b)/24\le d/6$.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §3, setting of Lemma 2, p. 162, and the $9^+$-face bound in the paragraph after Proposition 2, p. 163.
