# Six-cone Yao–Yao graphs have no uniform stretch bound, even in convex position

For every finite $t\ge1$ there is a finite set $P$ of distinct points in the Euclidean plane, in convex position (no point of $P$ lies in the convex hull of the other points of $P$), such that the graph $YY_6(P)$ is not a geometric $t$-spanner: some two points $u,v\in P$ are joined by no path in $YY_6(P)$ of Euclidean length at most $t\,\|u-v\|$. The number of cones stays $6$ while the point set varies with $t$.

Use the convention of Damian, Iacono and Winslow's §2. At every point the six cones are translates of the same six cones of angle $\pi/3$ at the origin, the first of which has its lower bounding ray along the positive horizontal axis. Each cone contains its clockwise bounding ray and not its counterclockwise one, that is, its starting ray in counterclockwise order and not its ending ray. The directed Yao step joins each point to a nearest point of $P$ in each of its nonempty cones. The pruning step keeps, at each point and in each of its cones, one shortest incoming arc whose sender lies in that cone. Orientations are then forgotten, edges are weighted by their Euclidean lengths, and distance ties are broken arbitrarily, as in their §1.

## Depends on

- [Incoming-edge pruning in a Yao–Yao graph](../incoming-pruning-in-a-yao-yao-graph.md), with six cones and the convention above.
- [Geometric spanner](../../../../../ComputerScience/computational-geometry/well-separated-pair-decompositions/geometric-spanner.md), with Euclidean edge lengths.
- Convex position: the whole set $P$ is convex independent, as in [Sets containing a convex $n$-gon](../../../part-01/convex-and-general-position-of-point-sets/has-convex-ngon.md).

## Proof depends on

None.

## Sources

- M. Damian, J. Iacono and A. Winslow, [*Spanning Properties of Theta–Theta-6*](https://doi.org/10.1007/s00373-020-02135-2), Graphs and Combinatorics 36 (2020), 525–538, read as the [author version, arXiv:1808.04744v1](https://arxiv.org/abs/1808.04744v1): §1 (p. 1), ties broken arbitrarily; §2 (pp. 2–3), the cones, their boundary convention and the Yao–Yao filtering step; §3 (pp. 3–4, Figure 3), the construction of a convex point set for which $YY_6$ is not a spanner, which the paper credits to N. M. El Molla's master's thesis (Villanova University, 2009).
