# Cayley graph path metric and word metric equivalence

For any group $G$ and generating set $S \subseteq G$, the graph-distance metric on the undirected Cayley graph $\operatorname{Cay}(G, S)$ coincides identically with the left-invariant word metric $d_S(g, h) = |g^{-1}h|_S$, and edge-geodesics in $\operatorname{Cay}(G, S)$ correspond to shortest words over $S \cup S^{-1}$.

Let $G$ be a group and $S \subseteq G$ a subset that generates $G$. Define the undirected simple Cayley graph $\operatorname{Cay}(G, S)$ with vertex set $G$ and an undirected edge between distinct vertices $g, h \in G$ whenever $g^{-1}h \in (S \cup S^{-1}) \setminus \{1\}$. Because $S$ generates $G$, $\operatorname{Cay}(G, S)$ is connected, so the shortest-path graph distance $d_{\operatorname{Cay}}(g, h)$ is a finite-valued metric on $G$.

**Theorem.** For all $g, h \in G$:

1. $d_{\operatorname{Cay}}(g, h) = d_S(g, h) = |g^{-1}h|_S$, where $|w|_S$ is the minimum length of a word over $(S \cup S^{-1}) \setminus \{1\}$ representing $w$ (with $|1|_S = 0$).
2. Left multiplication by any $k \in G$ is a graph automorphism of $\operatorname{Cay}(G, S)$ and an isometry of $(G, d_S)$.
3. A sequence of vertices $(v_0, v_1, \dots, v_n)$ in $\operatorname{Cay}(G, S)$ is a discrete geodesic segment from $g = v_0$ to $h = v_n$ if and only if $v_{i-1}^{-1} v_i = s_i \in (S \cup S^{-1}) \setminus \{1\}$ for each $1 \le i \le n$ and the word $s_1 s_2 \cdots s_n$ has minimum length $n = |g^{-1}h|_S$ representing $g^{-1}h$.

When the edges of $\operatorname{Cay}(G, S)$ are realized as unit-length intervals $[0, 1]$, the resulting geometric realization is a geodesic metric space whose restriction to the vertex set $G$ is $(G, d_S)$, and it is proper whenever $S$ is finite.

## Depends on

- [Cayley digraph](../../../../GraphTheory/algebraic-graph-theory/part-01/directed-cayley-graph.md)
- [Quasi-isometric finitely generated groups](../../actions-and-coarse-geometry/quasi-isometric-groups/quasi-isometric-finitely-generated-groups.md)
- [Geodesic segment](../../../../Geometry/metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md)

## Proof depends on

- [Cayley digraph](../../../../GraphTheory/algebraic-graph-theory/part-01/directed-cayley-graph.md)
- [Quasi-isometric finitely generated groups](../../actions-and-coarse-geometry/quasi-isometric-groups/quasi-isometric-finitely-generated-groups.md)
- [Geodesic segment](../../../../Geometry/metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md)

## Sources

- Clara Löh, *Geometric Group Theory: An Introduction*, Universitext, Springer, 2017, [DOI 10.1007/978-3-319-72254-2](https://doi.org/10.1007/978-3-319-72254-2), Chapter 3 and Section 5.1.
- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [DOI 10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Chapter I.8 (Cayley graphs and word metrics).
