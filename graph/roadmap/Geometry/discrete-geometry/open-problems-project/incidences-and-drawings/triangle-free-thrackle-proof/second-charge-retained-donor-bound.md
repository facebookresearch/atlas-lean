# The charge retained by a donor in the 1/24 step

Let $G$ be a finite simple, $2$-connected, triangle-free graph on $n>3$ vertices that admits a topological thrackle drawing. Fix a parity embedding of $G$ in the real projective plane. Exclude the case where $G$ has $12$ vertices and $14$ edges. A face of size at least $8$ whose first charge is at least $43/6$ has at least $7+1/24$ left after its outgoing transfers in the $1/24$ step, without counting incoming transfers. For a face of size $d\ge 9$, the charge left is at least $d-d/6\ge 7+1/2$.

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md).
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md), for triangle-freeness.
- [$k$-vertex-connected graph](../../../../../GraphTheory/paths-cycles-connectivity/vertex-connectivity/is-vertex-connected.md), with $k=2$.
- [Parity embedding in the projective plane](../projective-plane-parity-embedding.md).
- [Face size in a graph embedding](../face-size-in-a-graph-embedding.md).
- [First face charge in the thrackle edge bound](../first-face-charge-in-the-thrackle-edge-bound.md).
- [The 1/24 transfer between large faces](second-face-charge.md).

## Proof depends on

- [Counting the outgoing 1/24 transfers](second-charge-neighbor-count.md): for size $8$ the first charge $8-b/6\ge43/6$ forces at most five edges to $6$-faces.
- [The size-eight donor with five edges to size-six faces](second-charge-eight-face-five-bad-edges.md): this case gives the claimed lower bound.
- [The size-eight donor with fewer than five edges to size-six faces](second-charge-eight-face-fewer-bad-edges.md): the bound is strict in this case.
- [The retained charge for faces of size at least nine](second-charge-nine-plus-face-bound.md): this gives the stronger lower bound for every size $d\ge 9$.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §3, choice of embedding, p. 162, and the paragraph immediately after Proposition 2, p. 163.
