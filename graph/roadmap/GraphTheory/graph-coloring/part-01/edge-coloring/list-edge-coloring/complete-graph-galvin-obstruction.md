# The complete-graph obstruction to proper Galvin orientations at the chromatic index

**Theorem (McDonald, Theorem 5, pp. 7–8).** For every integer $n\geq 4$, let $K_n$ be the complete simple graph on $n$ vertices, let $L(K_n)$ be its incidence line graph, and let $k=\chi'(K_n)$ be its chromatic index. No choice of a vertex partition and a proper edge coloring with colors in $\{1,\ldots,k\}$ yields a proper Galvin orientation of $L(K_n)$ with respect to $k$.

## Proof idea

Write $(U,D)$ for the partition of $V(K_n)$ used by a candidate Galvin orientation. For even $n$, every color in a proper $k$-edge coloring occurs at every vertex. The outdegree bound rules out color $1$ on an edge inside $U$ and color $k$ on an edge inside $D$. Thus a color-$1$ edge has an endpoint in $D$. Starting at a vertex in $D$, following its color-$k$ edge and then its color-$1$ edge gives a triangle whose third edge is inside $D$ and has an intermediate color. In the line graph the three edges form a directed triangle, which has no kernel. For odd $n$, each color is missing at one vertex; the proof uses colors $2$ and $k-1$ to handle the missing extreme colors and again forces a directed triangle (McDonald, §3, Theorem 5, Figures 2–3, pp. 7–8).

This rules out the specified orientation certificate, not list edge colorings themselves (McDonald, §1, p. 2; §3, p. 10).

## Depends on

- [Chromatic index of a loopless multigraph](../multigraph-chromatic-index.md)
- [Proper Galvin orientations of line multigraphs](proper-galvin-orientations.md)

## Sources

- J. McDonald, [On Galvin orientations of line graphs and list-edge-colouring](https://arxiv.org/abs/1508.01820v1), §3, Theorem 5 and Figures 2–3, pp. 7–8 (the obstruction); §2, p. 4 (directed triangles and kernels); §1, p. 2, and §3, p. 10 (the distinction between proper orientations and list edge colorability).
