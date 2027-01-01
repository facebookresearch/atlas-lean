# Orthogonal point-drawings on the cubic lattice

Let $G$ be a finite simple graph with vertex set $V$. A *grid path* is a sequence $p_0, p_1, \dots, p_k$ of $k + 1 \ge 2$ different points of $\mathbb Z^3$ such that each $p_i - p_{i-1}$ is one of the six vectors $\pm (1, 0, 0)$, $\pm (0, 1, 0)$, $\pm (0, 0, 1)$. Its *bends* are the indices $i$ with $0 < i < k$ and $p_{i+1} - p_i \ne p_i - p_{i-1}$. A path with $b$ bends consists of $b + 1$ axis-parallel segments.

An *orthogonal point-drawing* of $G$ consists of an injective map $\varphi : V \to \mathbb Z^3$ and, for each edge $\{v, w\}$, a grid path from $\varphi(v)$ to $\varphi(w)$, such that

- a point $\varphi(u)$ is on the path of an edge only if $u$ is an endpoint of this edge, and
- the paths of two different edges have no common point, except $\varphi(u)$ if both edges have the endpoint $u$.

The first condition adds something only for vertices of degree $0$; for all other vertices it follows from the second one.

The paths of the edges at a vertex $v$ leave $\varphi(v)$ in different directions, so a graph with an orthogonal point-drawing has maximum degree at most $6$. If $G$ has a drawing, then every subgraph of $G$ has one with the same paths. If two graphs have drawings, their disjoint union has one, in which one of the two drawings is translated.

## Depends on

None.

## Proof depends on

None.

## Expansion

First compare the definition with the one in a paper on three-dimensional orthogonal drawings, for example D. R. Wood, *Lower bounds for the number of bends in three-dimensional orthogonal graph drawings* (Journal of Graph Algorithms and Applications 7, 2003), Section 1, p. 34 (not read; unverified). A good expansion gives a page to the simple consequences: the bound for the degree, subgraphs and disjoint unions.

## Sources

- [The Open Problems Project, problem 46](https://topp.openproblem.net/p46) (not read; unverified), for the kind of drawing. The formulation is given here.
- D. R. Wood, *Lower bounds for the number of bends in three-dimensional orthogonal graph drawings*, Journal of Graph Algorithms and Applications 7 (2003), Section 1, p. 34, for the bound of six on the degree (not read; unverified). The remarks on subgraphs, disjoint unions and isolated vertices are derived here.
