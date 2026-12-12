# Tutte's spring embedding theorem: convex straight-line drawings of 3-connected planar graphs

Pinning the outer face of a $3$-connected planar graph to a strictly convex polygon and placing each interior vertex at the barycenter of its neighbors automatically yields a crossing-free straight-line drawing in which every face is convex.

**Theorem (Tutte, 1963).** Let $G = (V, E)$ be a $3$-connected planar graph embedded in the plane with outer facial cycle $C_0$, and fix any strictly convex polygon $P \subset \mathbb{R}^2$ whose vertices correspond in cyclic order to the vertices of $C_0$. Then the linear system placing every interior vertex $v \in V \setminus V(C_0)$ at the strict barycenter (centroid) of its neighbors,

$$
p(v) = \frac{1}{\deg_G(v)} \sum_{u \in N_G(v)} p(u) \qquad (v \in V \setminus V(C_0)),
$$

has a unique solution $p : V \to \mathbb{R}^2$, and this solution defines a straight-line planar embedding of $G$ in which every bounded face is a convex polygon.

## Depends on

- [Straight-line planar graph](is-planar.md)

## Proof depends on

- [Straight-line planar graph](is-planar.md)
- [The grounded weighted Laplacian of an arc network is invertible](../../algebraic-graph-theory/part-01/graph-laplacians-and-cheeger-s-inequality/grounded-weighted-laplacian-is-unit.md)

## Expansion

Prove: (1) existence and uniqueness of the equilibrium position $p$ by showing the reduced graph Laplacian $L_{\mathrm{int}}$ on $V \setminus V(C_0)$ is strictly diagonally dominant / irreducibly diagonally dominant (since $G$ is connected to $C_0$), hence nonsingular; (2) the discrete maximum principle (every linear functional $\langle a, p(\cdot) \rangle$ attains its extrema on $C_0$, and the sublevel sets $\{v : \langle a, p(v) \rangle \le c\}$ and $\{v : \langle a, p(v) \rangle \ge c\}$ are connected); and (3) using $3$-connectivity, prove that no interior vertex has all neighbors collinear, every facial cycle maps to the boundary of a convex polygon with positive orientation, and the winding numbers of interior points sum to $1$, ruling out edge crossings and face overlaps.

## Sources

- W. T. Tutte, "How to draw a graph", *Proceedings of the London Mathematical Society* (3) 13(1) (1963), 743–767.
