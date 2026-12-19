# Cheeger–Gromoll splitting theorem

Every complete connected Riemannian manifold with nonnegative Ricci curvature that contains a globally minimizing geodesic line splits isometrically as a Riemannian product $N \times \mathbb{R}$.

Let $(M, g)$ be a complete, connected smooth Riemannian manifold without boundary of dimension $n \ge 2$ satisfying $\operatorname{Ric}_g \ge 0$ everywhere. Suppose $M$ contains a geodesic line $\gamma : \mathbb{R} \to M$ (so $d_g(\gamma(s), \gamma(t)) = |t - s|$ for all $s, t \in \mathbb{R}$).

Then there exists a complete, connected $(n - 1)$-dimensional Riemannian manifold $(N, g_N)$ (with $\operatorname{Ric}_{g_N} \ge 0$) such that $(M, g)$ is isometric to the Riemannian product $(N \times \mathbb{R}, g_N \oplus dt^2)$.

Combined with the Cheeger–Gromoll structure theorem, the universal cover of any compact manifold with $\operatorname{Ric} \ge 0$ splits isometrically as $\overline{M} \times \mathbb{R}^k$ with $\overline{M}$ compact and simply connected.

## Depends on

- [Ricci curvature bounded below](../../curvature-of-riemannian-manifolds/ricci-ge.md)
- [Geodesic rays, lines, and Busemann functions](busemann-function-and-lines.md)

## Proof depends on

- [Geodesic rays, lines, and Busemann functions](busemann-function-and-lines.md)
- [Laplacian comparison theorem](../../riemannian-volume/volume-comparison/laplacian-comparison-theorem.md)
- [Bochner–Weitzenböck identity](../../spectral-geometry/laplace-beltrami-operator/bochner-and-hodge-theory/bochner-weitzenbock-identity.md)
- [Harmonicity of the two Busemann functions of a line](line-busemann-harmonicity.md)
- [Parallel unit gradient of a line Busemann function](line-busemann-parallel-unit-gradient.md)

## Expansion


A complete expansion should factor the Cheeger–Gromoll proof into:

1. Showing that for a ray $\gamma$ on a complete manifold with $\operatorname{Ric} \ge 0$, the Busemann function $b_\gamma$ is superharmonic in the Calabi barrier sense via the Laplacian comparison theorem: $\Delta b_\gamma \le 0$.
2. Applying this to both $b_+ = b_\gamma$ and $b_- = b_{\gamma_-}$ of the line $\gamma$: since $b_+ + b_- \ge 0$, vanishes along $\gamma$, and satisfies $\Delta(b_+ + b_-) \le 0$, Calabi's strong maximum principle for barrier superharmonic functions forces $b_+ + b_- \equiv 0$, so $b_+$ is weakly harmonic and hence smooth by local elliptic regularity for scalar harmonic functions.
3. Showing $|\nabla b_+| \equiv 1$ via asymptotic rays, then applying the Bochner–Weitzenböck identity to deduce $\nabla^2 b_+ \equiv 0$.
4. Integrating the parallel unit gradient vector field $\nabla b_+$ to construct the global isometry $b_+^{-1}(0) \times \mathbb{R} \xrightarrow{\sim} M$.

[Harmonicity of the two Busemann functions of a line](line-busemann-harmonicity.md) gives the argument in step 2 once harmonic comparison is available. [Parallel unit gradient of a line Busemann function](line-busemann-parallel-unit-gradient.md) gives step 3. The cut-locus argument for harmonic comparison in step 1 and the global product construction in step 4 remain to be supplied.

## Sources

- J. Cheeger and D. Gromoll, [*The splitting theorem for manifolds of nonnegative Ricci curvature*](https://doi.org/10.4310/jdg/1214430220), J. Differential Geom. 6 (1971), 119–128, Theorem 2.
- J.-H. Eschenburg and E. Heintze, [*An elementary proof of the Cheeger–Gromoll splitting theorem*](https://doi.org/10.1007/BF01876506), Ann. Global Anal. Geom. 2 (1984), 141–151.
- P. Petersen, [*Riemannian Geometry*](https://doi.org/10.1007/978-3-319-26654-1), 3rd ed., Springer GTM 171, 2016, Ch. 7, §7.3, Theorem 7.3.5.
