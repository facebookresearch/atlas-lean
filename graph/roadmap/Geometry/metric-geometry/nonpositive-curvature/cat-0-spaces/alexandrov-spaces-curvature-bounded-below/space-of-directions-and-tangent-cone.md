# Space of directions and metric tangent cone of an Alexandrov space

At every point $p$ of an $n$-dimensional ($n \ge 2$) $\mathrm{CBB}(\kappa)$ Alexandrov space $X$, angles between minimizing geodesics exist, the completion of geodesic directions is a compact $(n - 1)$-dimensional $\mathrm{CBB}(1)$ space $\Sigma_p X$, and the pointed Gromov–Hausdorff blow-up of $(X, \lambda d, p)$ is the Euclidean cone $T_p X = \operatorname{Cone}(\Sigma_p X)$.

Let $(X, d)$ be an $n$-dimensional ($n \ge 2$) Alexandrov space of curvature $\ge \kappa$, and fix $p \in X$. (When $n = 1$, $\Sigma_p X$ consists of one boundary point or two points at distance $\pi$, with $T_p X$ a ray or line.)

**Existence of angles and space of directions.** For any two nontrivial minimizing geodesics $\gamma_1, \gamma_2$ starting at $p$, the comparison angle $\tilde\angle_\kappa(\gamma_1(s), p, \gamma_2(t))$ is nonincreasing in $s, t > 0$, so the limit angle

$$\angle(\gamma_1, \gamma_2) = \lim_{s, t \to 0^+} \tilde\angle_\kappa(\gamma_1(s), p, \gamma_2(t)) \in [0, \pi]$$

exists and defines a pseudometric on geodesic germs at $p$. Identifying zero-angle directions and taking the metric completion yields a compact $(n - 1)$-dimensional Alexandrov space $\Sigma_p X$ of curvature $\ge 1$ (with $\operatorname{diam}(\Sigma_p X) \le \pi$), the **space of directions** at $p$.

**Tangent cone.** As $\lambda \to \infty$, the rescaled pointed metric spaces $(X, \lambda d, p)$ converge in the pointed Gromov–Hausdorff sense to the metric Euclidean cone $T_p X = \operatorname{Cone}(\Sigma_p X)$ (an $n$-dimensional $\mathrm{CBB}(0)$ Alexandrov space).

## Depends on

- [Alexandrov space of curvature bounded below](alexandrov-space-curvature-bounded-below.md)
- [Toponogov–Burago–Gromov–Perelman globalization theorem](toponogov-globalization-for-alexandrov-spaces.md)
- [Pointed Gromov–Hausdorff convergence](../../../pointed-gromov-hausdorff-convergence/pointed-ghconverges.md)

## Proof depends on

- [Toponogov–Burago–Gromov–Perelman globalization theorem](toponogov-globalization-for-alexandrov-spaces.md)
- [Gromov's pointed precompactness theorem](../../../pointed-gromov-hausdorff-convergence/gromov-hausdorff-theory/gromov-pointed-precompactness-theorem.md)

## Expansion

A complete expansion should establish the triangle inequality for geodesic angles, compactness of $\Sigma_p X$ via curvature-bounded-below packing bounds, existence and uniqueness of the pointed Gromov–Hausdorff blow-up limit as the Euclidean cone $\operatorname{Cone}(\Sigma_p X)$, and the $(n - 1)$-dimensionality and $\mathrm{CBB}(1)$ property of $\Sigma_p X$ via Burago–Gromov–Perelman strainer theory.

## Sources

- Yu. Burago, M. Gromov, and G. Perelman, [*A. D. Alexandrov spaces with curvature bounded below*](https://doi.org/10.1070/RM1992v047n02ABEH000877), Russian Math. Surveys 47:2 (1992), 1–58, §7, Theorem 7.8.
- D. Burago, Yu. Burago, and S. Ivanov, [*A Course in Metric Geometry*](https://doi.org/10.1090/gsm/033), AMS GSM 33, 2001, Ch. 10, §10.9, Theorem 10.9.3, pp. 387–392.
