# When two thrackled cycles cross at their common vertex

Fix a thrackle drawing in the plane of a finite simple graph $G$ in the convention of Lovász, Pach, and Szegedy. Vertices are distinct points, and each edge is a Jordan arc joining its endpoints and passing through no other vertex. Incident edges meet only at their common endpoint, nonincident edges meet exactly once in a proper crossing, and no three edges have a common interior crossing.

Let $C_1$ and $C_2$ be cycles of $G$ with precisely one common vertex $v$. The two edges of $C_1$ incident with $v$ alternate with the two edges of $C_2$ incident with $v$ in the rotation at $v$ if and only if both cycle lengths are odd.

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md), with the additional convention excluding common interior crossings of three edges.
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycles-cycle-lengths-and-cycle-covers/cycle-covers/cycle.md).
- [Rotation at a vertex of a plane drawing](rotation-at-a-vertex-of-a-plane-drawing.md).

## Proof depends on

- [Two-coloring the faces of an even-degree plane graph](even-degree-plane-graph-face-coloring.md): the proof colors the cells of the complement of the curve representing $C_1$.

## Proof outline

In the proof of Lemma 2.2, write $k_i$ for the length of $C_i$. The two curves have $2(k_1-2)+(k_2-2)k_1$ crossings away from $v$, whose parity is that of $k_1k_2$. Color the cells separated by the first curve black and white so that cells across a boundary arc have different colors. Each crossing away from $v$ changes the color along the second curve. Its two branches at $v$ therefore lie locally on opposite sides of the first curve exactly when $k_1k_2$ is odd.

## Sources

- L. Lovász, J. Pach, and M. Szegedy, [*On Conway's Thrackle Conjecture*](https://doi.org/10.1007/PL00009322), *Discrete & Computational Geometry* 18 (1997), 369–376, §1, pp. 369–370 (drawing convention), §2, Lemma 2.2 and proof, pp. 371–372, and the local cyclic-order interpretation in the proof of Theorem 1.2, §3, p. 372.
