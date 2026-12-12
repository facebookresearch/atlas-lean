# The six-cone Theta graph with every closest arc is a 2-spanner for non-degenerate point sets

Let $P$ be a finite set of distinct points in the plane. Take the cones $C_{\Theta j}(p)$ of the [six-cone Theta graph](six-cone-theta-graph.md), and let the arcs of the graph $\Theta_6^{\rm all}(P)$ be all arcs $(p,r)$ with $r\in P\cap C_{\Theta j}(p)$ at least as close to $p$, by the distance from $p$ to the orthogonal projection on the bisector of the cone, as every other point of $P$ in that cone. Its even half has the arcs $(p,r)$ with $r$ in an even cone $C_{\Theta2}(p)$, $C_{\Theta4}(p)$ or $C_{\Theta6}(p)$. The set $P$ is **degenerate** if two points $p,q$ have both $(p,q)$ and $(q,p)$ as arcs of the even half, and **non-degenerate** otherwise. If $P$ is non-degenerate, then for any two points $p,q\in P$ there is a path from $p$ to $q$ in the undirected graph $\Theta_6^{\rm all}(P)$ of length at most $2|pq|$.

## Depends on

- [The six-cone Theta graph](six-cone-theta-graph.md), for the cones and the projection rule.

## Proof depends on

For a non-degenerate set the source identifies the undirected even half of the graph with the triangular-distance Delaunay triangulation of $P$ (its Theorem 2), which is a 2-spanner by a result of Chew.

## Sources

- N. Bonichon, C. Gavoille, N. Hanusse and D. Ilcinkas, *Connections between Theta-Graphs, Delaunay Triangulations, and Orthogonal Surfaces*, WG 2010, LNCS 6410, pp. 266–278 ([doi:10.1007/978-3-642-16926-7_25](https://doi.org/10.1007/978-3-642-16926-7_25)). Read in the [proceedings version](https://www.labri.fr/perso/ilcinkas/publications/WG2010.pdf), §2.1 (the directed Theta graph with every closest arc, Definition 1 of the half graph, degenerate sets), §3 (Theorem 2, for non-degenerate sets) and §4.1 (Corollary 1), whose proofs are omitted, and in the [HAL report hal-00454565v1](https://inria.hal.science/hal-00454565/document), which gives the proof of Theorem 2 and derives Corollary 1 from it and Chew's theorem. Corollary 1 is printed without the non-degeneracy hypothesis, which its derivation needs. The source does not say which boundary rays a cone includes. Bauer and Damian's Theorem 1 quotes the result without that hypothesis, for the graph with ties broken.
