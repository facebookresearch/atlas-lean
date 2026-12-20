# Tutte's spring embedding theorem: convex straight-line drawings of 3-connected planar graphs

Pinning the outer face of a $3$-connected planar graph to a strictly convex polygon and placing each interior vertex at the barycenter of its neighbors yields a crossing-free straight-line drawing in which every bounded face is convex.

**Theorem (Tutte, 1963).** Let $G = (V, E)$ be a $3$-connected planar graph embedded in the plane with outer facial cycle $C_0$, and fix any strictly convex polygon $P \subset \mathbb{R}^2$ whose vertices correspond in cyclic order to the vertices of $C_0$. Then the linear system placing every interior vertex $v \in V \setminus V(C_0)$ at the barycenter (centroid) of its neighbors,

$$
p(v) = \frac{1}{\deg_G(v)} \sum_{u \in N_G(v)} p(u) \qquad (v \in V \setminus V(C_0)),
$$

has a unique solution $p : V \to \mathbb{R}^2$, and this solution defines a straight-line planar embedding of $G$ in which every bounded face is a convex polygon.

## Depends on

- [Straight-line planar graph](is-planar.md)
- [$k$-vertex-connected graph](../../paths-cycles-connectivity/connectivity-cuts-and-menger/vertex-connectivity/is-vertex-connected.md)

## Proof depends on

- [The grounded weighted Laplacian of an arc network is positive definite](../../algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/grounded-weighted-laplacian-pos-def.md)

## Expansion

Prove: (1) existence and uniqueness of the equilibrium position $p$: grounding one outer vertex gives a positive-definite Laplacian ([The grounded weighted Laplacian of an arc network is positive definite](../../algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/grounded-weighted-laplacian-pos-def.md)), and the reduced Laplacian $L_{\mathrm{int}}$ on $V \setminus V(C_0)$ is a principal submatrix of a positive-definite matrix (grounding all of $C_0$), hence positive definite and invertible; (2) the discrete maximum principle (every linear functional $\langle a, p(\cdot) \rangle$ attains its extrema on $C_0$, and the sublevel sets $\langle a, p(\cdot) \rangle \le c$ and $\ge c$ are connected); and (3) using $3$-connectivity, prove that no interior vertex has all neighbors collinear, every facial cycle maps to the boundary of a positively oriented convex polygon, and every generic point inside $P$ is covered by exactly one inner face (covering-degree argument), ruling out edge crossings and face overlaps.

## Sources

- W. T. Tutte, "How to draw a graph", *Proceedings of the London Mathematical Society* (3) 13(1) (1963), 743–767.
