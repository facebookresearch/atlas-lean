# Counting the outgoing 1/24 transfers

Let $G$ be a finite simple, $2$-connected, triangle-free graph on $n>3$ vertices with a topological thrackle drawing, and fix a parity embedding of $G$ in the real projective plane. Exclude the case where $G$ has $12$ vertices and $14$ edges.

For a face $F$ of size $d\ge 8$, let $b$ count the edges separating $F$ from faces of size $6$. The first charge of $F$ is $d-b/6$. If that charge is at least $43/6$, let $s$ be the number of distinct other faces of size at least $8$ that share an edge with $F$. The $1/24$ step makes exactly $s$ outgoing transfers from $F$, and $s\le d-b$.

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md).
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md), for triangle-freeness.
- [$k$-vertex-connected graph](../../../../../GraphTheory/paths-cycles-connectivity/vertex-connectivity/is-vertex-connected.md), with $k=2$.
- [Parity embedding in the projective plane](../projective-plane-parity-embedding.md).
- [Face size in a graph embedding](../face-size-in-a-graph-embedding.md).
- [First face charge in the thrackle edge bound](../first-face-charge-in-the-thrackle-edge-bound.md).
- [The 1/24 transfer between large faces](second-face-charge.md).

## Proof depends on

The first transfer rule charges $1/6$ for each of the $b$ separating edges, even when several lead to the same $6$-face. The second rule counts neighbors, not edges. Choose one shared boundary edge for each distinct large neighbor. These edges are distinct and none leads to a $6$-face: an edge on the boundary of $F$ has at most one other face across it. The facial walk therefore has at least $b+s$ edge traversals, even when its length counts some edges with multiplicity.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §2, facial walks, size and adjacency, p. 161; §3, setting of Lemma 2, p. 162, and the first transfer rule and the paragraph after Proposition 2, p. 163. The count uses one shared edge per destination of the second transfer rule.
