# Parallel unit gradient of a line Busemann function

**Lemma (Cheeger–Gromoll, proof of Theorem 2, pp. 120–121).** Let $(M,g)$ be a complete connected Riemannian manifold whose Ricci tensor $\operatorname{Ric}_g$ is nonnegative. Let $\gamma:\mathbb{R}\to M$ be a geodesic line parametrized by arc length and write $d_g$ for the Riemannian distance. Suppose the forward Busemann function $b(x)=\lim_{t\to\infty}(d_g(x,\gamma(t))-t)$ is harmonic. Then its Riemannian gradient $V=\operatorname{grad}_g b$ is a parallel unit vector field: $\lVert V\rVert_g=1$ and $\nabla_X V=0$ for every tangent vector $X$, where $\nabla$ is the Levi-Civita connection.

**Proof.** The defining distance differences are $1$-Lipschitz by the triangle inequality, so their limit $b$ is $1$-Lipschitz. Since $b$ is smooth and harmonic, this gives $\lVert V\rVert_g\le1$.

Fix $x\in M$. For each sufficiently large positive integer $j$, let $\sigma_j$ be a unit-speed minimizing segment from $x$ to $\gamma(j)$, and put $f_j(z)=d_g(z,\gamma(j))-j$. The segment lengths are at least $j-d_g(x,\gamma(0))$, so they tend to infinity. Pass to a subsequence with convergent initial directions in the unit sphere of $T_xM$. The segments converge on bounded parameter intervals to a unit-speed geodesic $\sigma$ from $x$, by continuous dependence on the initial direction. Distance additivity on each segment gives $f_j(\sigma_j(s))=f_j(x)-s$ whenever the segment is defined at $s\ge0$. Local uniform convergence of $f_j$ to $b$ now gives $b(\sigma(s))=b(x)-s$ for every $s\ge0$. Differentiating at $s=0$ gives $g_x(V(x),\dot\sigma(0))=-1$. Since $\dot\sigma(0)$ is a unit vector, $\lVert V(x)\rVert_g\ge1$, proving $\lVert V\rVert_g=1$ everywhere.

Use the Laplacian convention $\Delta_g=\operatorname{div}_g\operatorname{grad}_g$. Write $V(\Delta_g b)$ for the derivative of $\Delta_g b$ along $V$, and $\lVert\nabla V\rVert_g^2=\sum_{i=1}^{n}\lVert\nabla_{e_i}V\rVert_g^2$ for the squared tensor norm, with $n=\dim M$ and $e_1,\ldots,e_n$ any orthonormal basis at the point. Since the Hessian of $b$ is the covariant derivative of $V$ with its vector index lowered by $g$, the Bochner–Weitzenböck identity gives

$$
\tfrac12\Delta_g\lVert V\rVert_g^2=\lVert\nabla V\rVert_g^2+V(\Delta_g b)+\operatorname{Ric}_g(V,V).
$$

The left-hand side vanishes because $V$ has constant unit length. Rearranging gives $\operatorname{Ric}_g(V,V)=-V(\Delta_g b)-\lVert\nabla V\rVert_g^2$. Harmonicity gives $\Delta_g b=0$, and nonnegative Ricci curvature then forces $\lVert\nabla V\rVert_g^2=0$. Thus $V$ is parallel.

## Depends on

- [Ricci curvature bounded below](../../curvature-of-riemannian-manifolds/ricci-ge.md)
- [Geodesic rays, lines, and Busemann functions](busemann-function-and-lines.md)

## Proof depends on

- [Bochner–Weitzenböck identity](../../spectral-geometry/laplace-beltrami-operator/bochner-and-hodge-theory/bochner-weitzenbock-identity.md)

## Sources

- J. Cheeger and D. Gromoll, [*The splitting theorem for manifolds of nonnegative Ricci curvature*](https://doi.org/10.4310/jdg/1214430220), J. Differential Geom. 6 (1971), 119–128, p. 119 for local uniform convergence; proof of Theorem 2, p. 120, equation (4) and the limiting-geodesic argument, and p. 121, the Ricci identity for the unit gradient.
