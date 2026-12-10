# Laplacian comparison theorem

On a complete $n$-dimensional Riemannian manifold with $\operatorname{Ric} \ge (n - 1)\kappa g$, the Laplace–Beltrami operator $\Delta r$ of the distance function $r(x) = d_g(p, x)$ is bounded above by the radial model-space Laplacian $(n - 1)\operatorname{sn}'_\kappa(r)/\operatorname{sn}_\kappa(r)$ away from $p$ and its cut locus, and globally in the barrier and distributional senses.

Let $(M, g)$ be a complete, connected smooth Riemannian manifold without boundary of dimension $n \ge 2$ satisfying $\operatorname{Ric}_g \ge (n - 1)\kappa g$ for a constant $\kappa \in \mathbb{R}$, and fix $p \in M$. Define the model radial function $\operatorname{sn}_\kappa(r)$ by $\sin(\sqrt{\kappa}r)/\sqrt{\kappa}$ for $\kappa > 0$, $r$ for $\kappa = 0$, and $\sinh(\sqrt{-\kappa}r)/\sqrt{-\kappa}$ for $\kappa < 0$.

Using the analyst sign convention $\Delta f = \operatorname{tr}_g(\nabla^2 f)$ (i.e., $\operatorname{div}(\nabla f)$), at every point $x \in M \setminus (\{p\} \cup \operatorname{Cut}(p))$ (with $r(x) < \pi/\sqrt{\kappa}$ when $\kappa > 0$), the distance function $r(x) = d_g(p, x)$ is smooth and satisfies

$$\Delta r(x) \le (n - 1)\frac{\operatorname{sn}'_\kappa(r(x))}{\operatorname{sn}_\kappa(r(x))}.$$

Moreover, the inequality holds globally on $M \setminus \{p\}$ in both the Calabi barrier sense and the distributional sense: for every nonnegative $\varphi \in C_c^\infty(M \setminus \{p\})$,

$$\int_M r \Delta\varphi\,dV_g \le \int_M (n - 1)\frac{\operatorname{sn}'_\kappa(r)}{\operatorname{sn}_\kappa(r)}\varphi\,dV_g.$$

## Depends on

- [Ricci curvature bounded below](../../curvature-of-riemannian-manifolds/ricci-ge.md)
- [Laplace–Beltrami operator](../../spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Hopf–Rinow theorem](../../hopf-rinow-theorem/hopf-rinow.md)
- [Riemannian volume](../riemannian-volume.md)

## Proof depends on

- [Second variation of energy and the index form](../../sphere-theorem/comparison-geometry/second-variation-and-index-form.md)
- [Covariant Hessian](../../riemannian-gradient-and-hessian/hessian.md)
- [Laplace–Beltrami operator](../../spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Sources

- P. Petersen, [*Riemannian Geometry*](https://doi.org/10.1007/978-3-319-26654-1), 3rd ed., Springer GTM 171, 2016, Ch. 7, §7.1, Lemma 7.1.2 and Theorem 7.1.9.
- J. M. Lee, [*Introduction to Riemannian Manifolds*](https://doi.org/10.1007/978-3-319-91755-9), 2nd ed., Springer GTM 176, 2018, Ch. 11, Theorem 11.16.
