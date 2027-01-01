# The six-cone Theta graph with every closest arc is a 2-spanner for non-degenerate point sets

Let $P$ be a finite set of distinct points in the plane. In this statement the six cones are **closed**: $C_{\Theta j}(p)$, $1\le j\le 6$, is the set of points $p+r(\cos\varphi,\sin\varphi)$ with $r\ge0$ and $(j-1)\pi/3\le\varphi\le j\pi/3$, so a point on a bounding ray of a cone lies in both cones that the ray bounds. Let the arcs of the graph $\Theta_6^{\rm all}(P)$ be all arcs $(p,r)$ with $r\in P\cap C_{\Theta j}(p)$, $r\ne p$, at least as close to $p$ as every other point of $P\cap C_{\Theta j}(p)\setminus\{p\}$, by the distance from $p$ to the orthogonal projection on the bisector of $C_{\Theta j}(p)$. Its even half has the arcs $(p,r)$ for which $r$ is a closest point, in the sense above, of an even cone $C_{\Theta2}(p)$, $C_{\Theta4}(p)$ or $C_{\Theta6}(p)$: $r\in C_{\Theta j}(p)$ for an even $j$, and $r$ is at least as close to $p$ as every other point of $P\cap C_{\Theta j}(p)\setminus\{p\}$ by the distance from $p$ to the orthogonal projection on the bisector of $C_{\Theta j}(p)$. An arc of $\Theta_6^{\rm all}(P)$ chosen only in an odd cone is not in the even half, even if its endpoint also lies on a bounding ray of an even cone. The set $P$ is **degenerate** if two points $p,q$ have both $(p,q)$ and $(q,p)$ as arcs of the even half, and **non-degenerate** otherwise. If $P$ is non-degenerate, then for any two points $p,q\in P$ there is a path from $p$ to $q$ in the undirected graph $\Theta_6^{\rm all}(P)$ of length at most $2|pq|$.

The hypothesis can fail: for $p=(0,0)$ and $q=(1,0)$ the point $q$ lies on the ray at angle $0$ that bounds $C_{\Theta6}(p)$ and $C_{\Theta1}(p)$, and $p$ lies on the ray at angle $\pi$ that bounds $C_{\Theta3}(q)$ and $C_{\Theta4}(q)$, so, each being the only other point of $P$, $q$ is a closest point of $C_{\Theta6}(p)$ and $p$ is a closest point of $C_{\Theta4}(q)$, and $(p,q)$ and $(q,p)$ are arcs of the even half. A degenerate set needs two points on a line whose direction is a multiple of $\pi/3$, since an arc of the even half and its reverse can both lie in even cones only when the direction lies on a bounding ray.

## Depends on

- [The six-cone Theta graph](six-cone-theta-graph.md), for the projection rule (the distance from the apex to the orthogonal projection on the bisector of a cone) only. The cones of that page are half-open, while the cones here are closed, because the source's notion of degenerate set needs points on bounding rays.

## Proof depends on

For a non-degenerate set the source identifies the undirected even half of the graph with the triangular-distance Delaunay triangulation of $P$ (its Theorem 2), which is a 2-spanner by a result of Chew. None of the three has a page; see Expansion.

## Expansion

A good expansion adds planned pages for the triangular-distance Delaunay graph (Definition 3 of the source, with the triangular distance, its Voronoi cells and non-ambiguous point sets), for Chew's theorem that it is a 2-spanner (L. P. Chew, "There are planar graphs almost as good as the complete graph", *J. Comput. System Sci.* 39 (2) (1989), 205–219, with a theorem locator once read), and for Theorem 2 of Bonichon, Gavoille, Hanusse and Ilcinkas, which identifies the even half graph of a non-degenerate set with it, and links them under `## Proof depends on`.

## Sources

- N. Bonichon, C. Gavoille, N. Hanusse and D. Ilcinkas, *Connections between Theta-Graphs, Delaunay Triangulations, and Orthogonal Surfaces*, WG 2010, LNCS 6410, pp. 266–278 ([doi:10.1007/978-3-642-16926-7_25](https://doi.org/10.1007/978-3-642-16926-7_25)). Read in the proceedings version (the author PDF, with its own page numbers 1–13) and in the [HAL report hal-00454565v1](https://inria.hal.science/hal-00454565), whose printed page numbers are used below.
  - Proceedings version, §2.1, pp. 5–6: the cone and nearest-neighbour definitions and the test for degeneracy.
  - HAL report, §3.1, proof of Lemma 2, p. 6: the half-graph cones are defined by weak inequalities. We use closed cones for both halves, since the proceedings account does not settle the boundary convention.
  - HAL report, §3, proof of Theorem 1, p. 8: degeneracy requires points on bounding rays.
  - Proceedings version, §3 and §4.1, p. 9: Theorem 2 identifies the half graph with the triangular-distance Delaunay graph for non-degenerate sets. Deriving Corollary 1 using Chew’s result requires the same restriction. [7] is L. P. Chew, "There are planar graphs almost as good as the complete graph", *J. Comput. System Sci.* 39 (2) (1989), 205–219.
  - For Definition 1 (proceedings, §2.1, p. 5), we follow the nearest-point interpretation of Lemma 1 in the HAL report (§3.1, p. 6, and §2.1, p. 3): an arc belongs to the even half only when it minimizes in an even cone.
- M. Bauer and M. Damian, *An Infinite Class of Sparse-Yao Spanners*, SODA 2013, pp. 184–196 ([author version, arXiv:1206.3628v1](https://arxiv.org/abs/1206.3628v1), the version read), §2, Theorem 1, p. 3. The all-point-set statement attributed to Bonichon et al. there uses a different graph, with half-open cones and a rule for breaking ties.
