# The size-eight donor with fewer than five edges to size-six faces

Let $G$ be a finite simple, $2$-connected, triangle-free graph on $n>3$ vertices with a topological thrackle drawing, and fix a parity embedding of $G$ in the real projective plane. Exclude the case where $G$ has $12$ vertices and $14$ edges.

Let $F$ be a face of size $8$ with $b\le 4$ edges separating it from faces of size $6$. Its first charge exceeds $43/6$, so it is eligible to donate in the $1/24$ step. It makes at most $8-b$ outgoing transfers and retains strictly more than $7+1/24$ before any incoming transfers are counted.

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md).
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md), for triangle-freeness.
- [$k$-vertex-connected graph](../../../../../GraphTheory/paths-cycles-connectivity/vertex-connectivity/is-vertex-connected.md), with $k=2$.
- [Parity embedding in the projective plane](../projective-plane-parity-embedding.md).
- [Face size in a graph embedding](../face-size-in-a-graph-embedding.md).
- [First face charge in the thrackle edge bound](../first-face-charge-in-the-thrackle-edge-bound.md).
- [The 1/24 transfer between large faces](second-face-charge.md).

## Proof depends on

- [Counting the outgoing 1/24 transfers](second-charge-neighbor-count.md): the first charge is $8-b/6$, and there are at most $8-b$ charges of $1/24$ to subtract. The result is at least $8-b/6-(8-b)/24=(184-3b)/24\ge 43/6>7+1/24$.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §3, setting of Lemma 2, p. 162, and the charge rules and the restriction on equality after Proposition 2, p. 163.
