# Stretch bound for the overlapping Yao graph

For an integer $k>24$, define

$$
\tau_k=\bigl(1-2\sin(\pi/k+\pi/8)\bigr)^{-1}.
$$

For every finite set $P$ of distinct planar sites, the underlying undirected graph of $OY_k(P)$ is a geometric $\tau_k$-spanner. Thus for every $u,v\in P$, its shortest-path length is at most $\tau_k\|u-v\|$.

## Depends on

- [Overlapping Yao graphs](overlapping-yao-graph.md).
- [Geometric spanner](../../../../../ComputerScience/computational-geometry-and-graphics/proximity-and-geometric-algorithms/well-separated-pair-decompositions/geometric-spanner.md).

## Proof depends on

- [Detour bound in a sector](sector-detour-bound.md). Put the direction of $uv$ into one of the angular intervals starting at $2j\pi/k+\pi/4$ with width $2\pi/k$. Its enclosing overlapping sector starts at $2j\pi/k$. The maximal angular deviation of $uv$ from an end of that sector is at most $2\pi/k+\pi/4<\pi/3$.
- Induction on the Euclidean distances of site pairs. If the chosen outgoing arc goes to $w$ instead of $v$, the detour bound gives both $\|v-w\|<\|u-v\|$ and $\|u-w\|\leq \tau_k(\|u-v\|-\|v-w\|)$. The induction bounds the remaining path from $w$ to $v$; it does not assert that the directed arc from $w$ to $v$ exists.

## Sources

- J. Li and W. Zhan, [*Almost All Even Yao-Yao Graphs Are Spanners*](https://doi.org/10.4230/LIPIcs.ESA.2016.62), ESA 2016, §3, Lemma 8 and Figure 3, pp. 62:6–62:7.
