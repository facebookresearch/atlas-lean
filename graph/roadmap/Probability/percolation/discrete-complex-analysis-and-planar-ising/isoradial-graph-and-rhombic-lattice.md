# Isoradial graph and rhombic lattice

An isoradial graph is a planar graph embedded in the complex plane so that every face is inscribed in a circle of a common positive radius $\delta$ containing its circumcenter in its interior, yielding a dual rhombic tiling called the diamond graph.

Let $G = (V(G), E(G))$ be a planar graph embedded in $\mathbb{C}$ with straight edges and no edge crossings. The embedding is **$\delta$-isoradial** ($\delta > 0$) if every bounded face (and, for an infinite planar graph, every face) $u \in V(G^*)$ is inscribed in a circle of radius $\delta$ whose center lies strictly inside the face $u$, and the dual graph $G^*$ is embedded by placing each dual vertex at the circumcenter of its corresponding face.

Joining each primal vertex $v \in V(G)$ to the circumcenters $u \in V(G^*)$ of its incident faces produces a planar bipartite tiling of the domain by convex rhombi of side length $\delta$, called the **diamond graph** (or **rhombic lattice**) $\diamondsuit(G)$ with vertex set $V(G) \sqcup V(G^*)$. Every primal edge $e = (v_1 v_2) \in E(G)$ and its dual edge $e^* = (u_1 u_2) \in E(G^*)$ form the orthogonal diagonals of a rhombus $z_e = (v_1, u_1, v_2, u_2)$ of side length $\delta$ with **half-angle** $\theta_e \in (0, \pi/2)$ at $v_1$ and $v_2$, so that

$$
|v_2 - v_1| = 2\delta \cos \theta_e, \qquad |u_2 - u_1| = 2\delta \sin \theta_e.
$$

An isoradial graph satisfies the **bounded-angles condition** with parameter $\eta \in (0, \pi/4]$ if $\theta_e \in [\eta, \pi/2 - \eta]$ for every rhombus $z_e$; this ensures uniform non-degeneracy of all diagonals ($|v_2 - v_1|, |u_2 - u_1| \ge 2\delta \sin \eta > 0$). The square grid $\delta\sqrt{2}\,\mathbb{Z}^2$ is the special case $\theta_e = \pi/4$ for all edges.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. J. Duffin, *Potential theory on a rhombic lattice*, J. Combin. Theory 5 (1968), 258–272, [ScienceDirect](https://doi.org/10.1016/S0021-9800(68)80072-9), Section 1.
- R. Kenyon, *The Laplacian and Dirac operators on critical planar graphs*, Invent. Math. 150 (2002), 409–439, [Springer](https://doi.org/10.1007/s00222-002-0249-4), Section 2.
- D. Chelkak and S. Smirnov, *Discrete complex analysis on isoradial graphs*, Adv. Math. 228 (2011), 1590–1630, [ScienceDirect](https://doi.org/10.1016/j.aim.2011.06.025), Section 2.1.
