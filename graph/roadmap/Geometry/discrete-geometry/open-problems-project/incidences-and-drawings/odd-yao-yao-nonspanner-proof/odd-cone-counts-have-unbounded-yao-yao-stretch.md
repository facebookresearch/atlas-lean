# Odd Yao–Yao graphs have no uniform stretch bound

Fix an integer $k\geq 1$. For every finite real $t\geq 1$, there is a finite set $P$ of distinct points in the Euclidean plane for which $YY_{2k+1}(P)$ is not a geometric $t$-spanner. The cone count $2k+1$ is fixed as the point sets vary. Measure angles counterclockwise from the same positive horizontal axis at every site. Each sector excludes its starting ray and includes its ending ray. Use these sectors for both selections, and forget arc orientations only after incoming-edge pruning. Each undirected edge is weighted by Euclidean length.

## Depends on

- [Incoming-edge pruning in a Yao–Yao graph](../incoming-pruning-in-a-yao-yao-graph.md), using right-closed sectors.
- [Geometric spanner](../../../../../ComputerScience/computational-geometry/well-separated-pair-decompositions/geometric-spanner.md).

## Proof depends on

- [Unbounded stretch with three cones](three-cone-yao-yao-stretch.md), for $k=1$.
- [Unbounded stretch with five cones](five-cone-yao-yao-stretch.md), for $k=2$.
- [Divergence of the root-endpoint distance](recursive-odd-yao-yao-endpoint-distance.md), for $k\geq 3$, with the root endpoints at Euclidean distance one.

## Remarks

The source's claims beyond the statement above. Jin, Li and Zhan (SoCG 2018, §1, p. 49:3) write that Conjecture 4 “is false for odd Yao-Yao graphs”.

## Sources

- Y. Jin, J. Li and W. Zhan, [*Odd Yao-Yao Graphs are Not Spanners*](https://doi.org/10.4230/LIPIcs.SoCG.2018.49), SoCG 2018, LIPIcs 99, 49:1–49:15, Definitions 1–3 (pp. 49:1–49:2), Theorem 5 (p. 49:3), and §2 (pp. 49:3–49:5).
