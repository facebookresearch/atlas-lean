# Cartan–Hadamard theorem

On a complete connected Riemannian manifold with nonpositive sectional curvature ($K \le 0$), the exponential map at every point is a smooth covering map. In particular, the universal cover of $M$ is diffeomorphic to $\mathbb{R}^n$ and any two points in a simply connected complete manifold of $K \le 0$ are joined by a unique geodesic.

Let $(M, g)$ be a complete, connected smooth Riemannian manifold without boundary of dimension $n \ge 1$ whose sectional curvature satisfies $K_M \le 0$ everywhere. Then:

1. No geodesic in $M$ has conjugate points.
2. For every $p \in M$, the Riemannian exponential map $\exp_p : T_p M \to M$ is a smooth covering map.
3. If $M$ is simply connected, then $\exp_p : T_p M \to M$ is a global diffeomorphism (hence $M$ is diffeomorphic to $\mathbb{R}^n$), and every pair of points $x, y \in M$ is joined by a unique minimizing geodesic segment.

In particular, every complete connected Riemannian manifold with $K \le 0$ is aspherical ($\pi_k(M) = 0$ for all $k \ge 2$).

The proof uses Rauch comparison to show $\exp_p : T_p M \to M$ is a local diffeomorphism, pulls back $g$ to a complete Riemannian metric $\exp_p^* g$ on $T_p M$ (whose radial rays from $0$ are complete geodesics), and applies the fact that a local isometry from a complete connected Riemannian manifold is a covering map.

## Depends on

- [Sectional curvature bounded above](../../curvature-of-riemannian-manifolds/sectional-curvature-le.md)
- [Hopf–Rinow theorem](../../hopf-rinow-theorem/hopf-rinow.md)
- [Is Riemannian Exp](../../riemannian-exponential-map-injectivity-radius-an/is-riemannian-exp.md)
- [Has No Conjugate Points](../../covariant-derivatives-along-curves-jacobi-fields/has-no-conjugate-points.md)

## Proof depends on

- [Rauch comparison theorem](rauch-comparison-theorem.md)
- [Hopf–Rinow theorem](../../hopf-rinow-theorem/hopf-rinow.md)

## Sources

- M. P. do Carmo, [*Riemannian Geometry*](https://doi.org/10.1007/978-1-4757-2201-7), Birkhäuser, 1992, Ch. 7, Theorem 3.1, pp. 149–152.
- J. M. Lee, [*Introduction to Riemannian Manifolds*](https://doi.org/10.1007/978-3-319-91755-9), 2nd ed., Springer GTM 176, 2018, Ch. 12, Theorem 12.8, pp. 346–348.
