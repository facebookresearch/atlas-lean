# Geodesic velocity curves

Let $(M, g)$ be a spacetime with Levi-Civita connection
$\nabla$ and let $s \subseteq \mathbb{R}$. A curve $u : \mathbb{R} \to TM$, with base curve
$\gamma$ ($\gamma(t)$ the base point of $u(t)$), is a geodesic velocity curve on $s$ when for
every $t \in s$: $\gamma$ has derivative $u(t)$ at $t$ within $s$; and for every vector field
$W$ on $M$ differentiable at $\gamma(t)$, the function $r \mapsto g(u(r), W(\gamma(r)))$ has
derivative $g(u(t), \nabla_{u(t)} W)$ at $t$ within $s$. These are derivative conditions within
$s$: they constrain the velocity on nondegenerate intervals, including one-sided derivatives at
endpoints, but impose no restriction at an isolated parameter. In particular, every $u$ satisfies
the predicate on a singleton.

## Sources

- O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (geodesics).
