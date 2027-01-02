# Non-asymptotic convergence rates for geodesically convex first-order optimization

On a geodesically convex domain of diameter $D$ in a Hadamard manifold of sectional curvature bounded below by $\kappa \le 0$, Riemannian subgradient, gradient descent, and RSGD achieve explicit non-asymptotic convergence rates scaling with the curvature factor $\zeta(\sqrt{|\kappa|} D)$.

Let $(M, g)$ be a Hadamard manifold (complete, simply connected, nonpositively curved) whose sectional curvature is uniformly bounded below by $\kappa \le 0$, let $X \subseteq M$ be a compact [geodesically convex](geodesic-convexity-and-smoothness.md) domain of diameter $D > 0$ containing the minimizer $x^* \in \operatorname*{arg\,min}_{x \in X} f(x)$ and all iterates, and put $\zeta_0 = \zeta(\sqrt{|\kappa|} D) = \sqrt{|\kappa|} D \coth(\sqrt{|\kappa|} D)$ (with $\zeta_0 = 1$ for $\kappa = 0$). Take $t$ to be a positive integer. Use positive Lipschitz and smoothness bounds $L_f>0$ and $L_g>0$ in the respective step-size formulas, and initialize each geodesic average at $\bar{x}_1=x_1$.

**Nonsmooth geodesically convex ($L_f$-Lipschitz) objectives (Theorem 9).** Deterministic Riemannian subgradient updates $x_{s+1} = \exp_{x_s}(-\eta g_s)$ with $\|g_s\|\le L_f$ at each step, constant step size $\eta = \frac{D}{L_f \sqrt{\zeta_0\, t}}$ and geodesic averaging $\bar{x}_1 = x_1$, $\bar{x}_{s+1} = \exp_{\bar{x}_s}\!\left(\frac{1}{s+1}\exp_{\bar{x}_s}^{-1}(x_{s+1})\right)$ satisfy

$$f(\bar{x}_t) - f(x^*) \le D\, L_f\, \sqrt{\frac{\zeta_0}{t}}.$$

**Strongly geodesically convex stochastic subgradient (Theorem 12).** If $f$ is $\mu$-strongly geodesically convex ($\mu > 0$) with stochastic subgradients that are unbiased conditionally on $x_s$ ($\mathbb{E}[\tilde{g}_s \mid x_s]$ is a subgradient of $f$ at $x_s$) and satisfy $\mathbb{E}[\|\tilde{g}_s\|_{x_s}^2] \le G^2$, step sizes $\eta_s = \frac{2}{\mu(s + 1)}$ and weighted geodesic averaging $\bar{x}_1 = x_1$, $\bar{x}_{s+1} = \exp_{\bar{x}_s}\!\left(\frac{2}{s+2}\exp_{\bar{x}_s}^{-1}(x_{s+1})\right)$, which gives $x_s$ a weight proportional to $s$, satisfy

$$\mathbb{E}\bigl[f(\bar{x}_t) - f(x^*)\bigr] \le \frac{2\, \zeta_0\, G^2}{\mu(t + 1)}.$$

**Smooth geodesically convex ($L_g$-smooth) gradient descent (Theorem 13).** With constant step size $\eta = 1/L_g$ and $t > 1$,

$$f(x_t) - f(x^*) \le \frac{\zeta_0\, L_g\, D^2}{2(\zeta_0 + t - 2)}.$$

**Smooth and $\mu$-strongly geodesically convex gradient descent (Theorem 15).** With $\eta = 1/L_g$ and $\epsilon = \min\!\left\{\frac{1}{\zeta_0},\; \frac{\mu}{L_g}\right\}$, for all $t > 1$,

$$f(x_t) - f(x^*) \le \frac{(1 - \epsilon)^{t - 2}\, L_g\, D^2}{2}.$$

## Depends on

- [Sectional curvature bounded below](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/sectional-curvature-ge.md)
- [Is Riemannian Exp](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/is-riemannian-exp.md)
- [Geodesically convex sets, geodesically convex functions, and Riemannian L-smoothness](geodesic-convexity-and-smoothness.md)
- [Trigonometric cosine-law comparison inequality for Riemannian optimization](riemannian-trigonometric-cosine-comparison.md)

## Proof depends on

- [Trigonometric cosine-law comparison inequality for Riemannian optimization](riemannian-trigonometric-cosine-comparison.md)

## Sources

- H. Zhang and S. Sra, [First-order methods for geodesically convex optimization](https://proceedings.mlr.press/v49/zhang16b.html), *Proceedings of the 29th Annual Conference on Learning Theory (COLT 2016)*, PMLR 49, 2016, 1617–1638, Theorems 9, 12, 13, and 15 (§3.2 in the COLT version).
- N. Boumal, [*An Introduction to Optimization on Smooth Manifolds*](https://doi.org/10.1017/9781009166164), Cambridge University Press, 2023, Chapter 11, §11.5.
