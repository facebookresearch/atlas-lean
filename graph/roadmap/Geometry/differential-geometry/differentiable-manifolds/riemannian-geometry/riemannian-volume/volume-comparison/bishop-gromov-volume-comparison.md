# Bishop–Gromov relative volume comparison theorem

On a complete $n$-dimensional Riemannian manifold with $\operatorname{Ric} \ge (n - 1)\kappa g$, the ratio of the volume of a geodesic ball $B(p, r)$ to the volume of a ball of the same radius in the $n$-dimensional model space $M_\kappa^n$ is nonincreasing in $r$ and at most one.

Let $(M, g)$ be a complete, connected smooth Riemannian manifold without boundary of dimension $n \ge 2$ satisfying $\operatorname{Ric}_g \ge (n - 1)\kappa g$ for a constant $\kappa \in \mathbb{R}$. Let $V_\kappa^n(r)$ be the volume of a geodesic ball of radius $r > 0$ (given by $\omega_{n-1}\int_0^r \operatorname{sn}_\kappa(t)^{n-1}\,dt$) in the complete simply connected $n$-dimensional space form $M_\kappa^n$ of constant sectional curvature $\kappa$ (with $r \le \pi/\sqrt{\kappa}$ when $\kappa > 0$, where $\omega_{n-1}$ is the $(n-1)$-volume of $S^{n-1}(1)$).

Then for every $p \in M$ and all $0 < r_1 \le r_2$ (with $r_2 \le \pi/\sqrt{\kappa}$ if $\kappa > 0$),

$$\frac{\operatorname{Vol}_g(B(p, r_2))}{V_\kappa^n(r_2)} \le \frac{\operatorname{Vol}_g(B(p, r_1))}{V_\kappa^n(r_1)} \le 1.$$

Moreover, equality $\operatorname{Vol}_g(B(p, r)) = V_\kappa^n(r)$ holds for some $r > 0$ if and only if $B(p, r)$ is isometric to the model ball of radius $r$ in $M_\kappa^n$.

## Depends on

- [Ricci curvature bounded below](../../curvature-of-riemannian-manifolds/ricci-ge.md)
- [Riemannian volume](../riemannian-volume.md)
- [Laplacian comparison theorem](laplacian-comparison-theorem.md)

## Proof depends on

- [Laplacian comparison theorem](laplacian-comparison-theorem.md)
- [Riemannian volume](../riemannian-volume.md)
- [Hopf–Rinow theorem](../../hopf-rinow-theorem/hopf-rinow.md)

## Sources

- P. Petersen, [*Riemannian Geometry*](https://doi.org/10.1007/978-3-319-26654-1), 3rd ed., Springer GTM 171, 2016, Ch. 7, §7.1, Lemma 7.1.4 and Theorem 7.1.12.
- J. M. Lee, [*Introduction to Riemannian Manifolds*](https://doi.org/10.1007/978-3-319-91755-9), 2nd ed., Springer GTM 176, 2018, Ch. 11, Theorem 11.19, pp. 338–341.
- M. Gromov, [*Metric Structures for Riemannian and Non-Riemannian Spaces*](https://doi.org/10.1007/978-0-8176-4583-0), Birkhäuser, 1999, Ch. 5, §5.3.
