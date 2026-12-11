# Once-subdivided cliques transduce all finite graphs

The class of $1$-subdivisions of finite cliques [transduces](first-order-graph-transductions.md) the class of all finite simple undirected graphs. The $1$-subdivision of $K_n$ replaces each edge $uv$ by a path through one new vertex $s_{uv}$; different edges have different subdivision vertices.

## Proof

Given a target graph $H$ on $n$ vertices, take the $1$-subdivision of the clique on $V(H)$. Mark $s_{uv}$ with colour $2$ exactly when $uv$ is an edge of $H$. Give every other vertex colour $1$. Interpret adjacency by

$$
\varphi(x,y)=\exists z\,\bigl(C_2(z)\land E(x,z)\land E(z,y)\bigr).
$$

For any two distinct original vertices $u,v$, their unique common neighbour in the subdivision is $s_{uv}$. Thus the formula holds of $u,v$ exactly when $uv$ belongs to $H$. Restricting the interpreted graph to the original vertices gives $H$, retaining isolated vertices as well. The empty graph is obtained by retaining no vertices.

## Depends on

- [First-order transductions of graph classes](first-order-graph-transductions.md)
- [Subdivisions of a graph](../../extremal-graph-theory/tur-n-numbers-of-bipartite-graphs/subdivision.md)

## Proof depends on

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, [“Flip-breakability: a combinatorial dichotomy for monadically dependent graph classes”](https://doi.org/10.1145/3618260.3649739), STOC 2024, §1, p. 1551 (marking the subdivision vertices to encode edges); [full version, arXiv:2403.15201v2](https://arxiv.org/abs/2403.15201v2), §1.
