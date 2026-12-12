# Bonnet–Myers theorem

A complete connected $n$-dimensional Riemannian manifold ($n \ge 2$) whose Ricci curvature satisfies $\operatorname{Ric} \ge (n - 1) K_{\min} g$ with $K_{\min} > 0$ has intrinsic diameter at most $\pi / \sqrt{K_{\min}}$, is compact, and has finite fundamental group.

Let $(M, g)$ be a complete, connected smooth Riemannian manifold without boundary of dimension $n \ge 2$, and suppose there exists a positive constant $K_{\min} > 0$ such that for every $x \in M$ and every $v \in T_x M$,

$$\operatorname{Ric}_x(v, v) \ge (n - 1) K_{\min} g_x(v, v).$$

(In particular, this holds whenever all sectional curvatures satisfy $K_M \ge K_{\min} > 0$.) Then:

**Diameter bound.** Every minimizing geodesic in $M$ has length at most $\pi / \sqrt{K_{\min}}$, so

$$\operatorname{diam}(M, d_g) \le \frac{\pi}{\sqrt{K_{\min}}}.$$

**Compactness and finite fundamental group.** By the Hopf–Rinow theorem, closed bounded subsets are compact, so $M$ is compact. The universal Riemannian covering $(\widetilde{M}, \tilde g)$ is also complete with $\operatorname{Ric}_{\tilde g} \ge (n - 1) K_{\min} \tilde g$, hence compact, so $\pi_1(M)$ is finite.

Using the same curvature sign convention as the second-variation index form, choosing a parallel orthonormal normal frame $E_1, \dots, E_{n-1}$ along a unit-speed minimizing geodesic $\gamma : [0, L] \to M$, and setting $V_i(t) = \sin(\pi t / L) E_i(t)$ yields

$$0 \le \sum_{i=1}^{n-1} I(V_i, V_i) \le (n - 1)\left(\frac{\pi^2}{L^2} - K_{\min}\right)\frac{L}{2},$$

forcing $L \le \pi/\sqrt{K_{\min}}$.

## Depends on

- [Ricci curvature bounded below](../../curvature-of-riemannian-manifolds/ricci-ge.md)
- [Hopf–Rinow theorem](../../hopf-rinow-theorem/hopf-rinow.md)
- [Second variation of energy and the index form](second-variation-and-index-form.md)

## Proof depends on

- [Second variation of energy and the index form](second-variation-and-index-form.md)
- [Hopf–Rinow theorem](../../hopf-rinow-theorem/hopf-rinow.md)
- [Ricci curvature bounded below](../../curvature-of-riemannian-manifolds/ricci-ge.md)

## Sources

- S. B. Myers, [*Riemannian manifolds with positive mean curvature*](https://doi.org/10.1215/S0012-7094-41-00832-3), Duke Math. J. 8 (1941), 401–404.
- J. M. Lee, [*Introduction to Riemannian Manifolds*](https://doi.org/10.1007/978-3-319-91755-9), 2nd ed., Springer GTM 176, 2018, Ch. 11, Theorem 11.8, pp. 331–333.
- M. P. do Carmo, [*Riemannian Geometry*](https://doi.org/10.1007/978-1-4757-2201-7), Birkhäuser, 1992, Ch. 9, Theorem 3.1, pp. 200–202.
