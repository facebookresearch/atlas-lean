# Simons's identity, minimal hypercone stability, and Bernstein's theorem up to n = 7

Simons's elliptic identity for $|A|^2$ forces the first stability eigenvalue of any non-totally-geodesic minimal hypersurface $\Sigma^{k-2} \subset S^{k-1}(1)$ to be at most $-(k - 2)$, ruling out non-flat stable minimal hypercones in $\mathbb{R}^k$ for $3 \le k \le 7$ and proving Bernstein's theorem for entire minimal graphs over $\mathbb{R}^n$ for $n \le 7$.

1. (**Simons's identity.**) Let $\Sigma^m$ ($m \ge 1$) be a smooth minimal hypersurface ($H \equiv 0$) with second fundamental form $A$ and analyst Laplace–Beltrami operator $\Delta_\Sigma$.
   - If $\Sigma^m \subset \mathbb{R}^{m+1}$, then

$$\frac{1}{2}\Delta_\Sigma |A|^2 = |\nabla A|^2 - |A|^4.$$

   - If $\Sigma^{k-2} \subset S^{k-1}(1)$ ($k \ge 3$) is a minimal hypersurface in the unit round $(k - 1)$-sphere, then

$$\frac{1}{2}\Delta_\Sigma |A_\Sigma|^2 = |\nabla A_\Sigma|^2 + |A_\Sigma|^2\bigl((k - 2) - |A_\Sigma|^2\bigr).$$

2. (**Nonexistence of stable minimal hypercones for $k \le 7$.**) Let $C^{k-1} = \{r\omega : r > 0,\, \omega \in \Sigma^{k-2}\} \subset \mathbb{R}^k$ ($k \ge 3$) be a minimal hypercone smooth away from the origin, with compact link $\Sigma^{k-2} = C \cap S^{k-1}(1)$. Stability of $C^{k-1}$ in $\mathbb{R}^k$ is equivalent via the one-dimensional Hardy inequality on $(0, \infty)$ to $\lambda_1(-\Delta_\Sigma - |A_\Sigma|^2) \ge -\frac{(k - 3)^2}{4}$. Testing Simons's spherical identity against $|A_\Sigma|$ shows that any non-totally-geodesic link obeys $\lambda_1(-\Delta_\Sigma - |A_\Sigma|^2) \le -(k - 2)$. Because

$$k - 2 > \frac{(k - 3)^2}{4} \qquad \Longleftrightarrow \qquad k^2 - 10k + 17 < 0 \qquad \Longleftrightarrow \qquad k \in \{3, 4, 5, 6, 7\},$$

every stable minimal hypercone $C^{k-1} \subset \mathbb{R}^k$ smooth away from the origin is a flat hyperplane for all $3 \le k \le 7$.

3. (**Bernstein's theorem up to $n = 7$ and interior regularity.**) Combined with De Giorgi's blow-down reduction from entire minimal graphs over $\mathbb{R}^n$ to area-minimizing hypercones in $\mathbb{R}^n$ and Federer's dimension reduction, every entire $C^2$ solution $u : \mathbb{R}^n \to \mathbb{R}$ of the minimal surface equation $\operatorname{div}(\nabla u / \sqrt{1 + |\nabla u|^2}) = 0$ is affine linear for all $1 \le n \le 7$, and every area-minimizing integral hypersurface in an ambient Riemannian manifold of dimension at most $7$ is smooth away from its boundary.

## Depends on

- [First and second variation of hypersurface area and the Jacobi operator](../mean-curvature-flow/first-and-second-variation-of-hypersurface-area.md)
- [The height equation and Scherk’s graph](../../minimal-surfaces/height-equation.md)
- [Round Sphere Metric](../../../../../differentiable-manifolds/riemannian-geometry/conformal-classes-of-riemannian-metrics/round-sphere-metric.md)
- [Laplace–Beltrami operator](../../../../../differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Proof depends on

- [First and second variation of hypersurface area and the Jacobi operator](../mean-curvature-flow/first-and-second-variation-of-hypersurface-area.md)
- [Laplace–Beltrami operator](../../../../../differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Round Sphere Metric](../../../../../differentiable-manifolds/riemannian-geometry/conformal-classes-of-riemannian-metrics/round-sphere-metric.md)

## Sources

- J. Simons, [*Minimal varieties in Riemannian manifolds*](https://doi.org/10.2307/1970556), Ann. of Math. (2) 88 (1968), 62–105, Theorem 5.3.1 and Theorem 6.1.1.
- E. Giusti, [*Minimal Surfaces and Functions of Bounded Variation*](https://doi.org/10.1007/978-1-4684-9486-0), Monographs in Mathematics 80, Birkhäuser, 1984, Ch. 10, Theorem 10.10, and Ch. 17, Theorem 17.8.
- T. H. Colding and W. P. Minicozzi II, [*A Course in Minimal Surfaces*](https://doi.org/10.1090/gsm/121), AMS Graduate Studies in Mathematics 121, 2011, Ch. 1, §1.8 and Ch. 2.
