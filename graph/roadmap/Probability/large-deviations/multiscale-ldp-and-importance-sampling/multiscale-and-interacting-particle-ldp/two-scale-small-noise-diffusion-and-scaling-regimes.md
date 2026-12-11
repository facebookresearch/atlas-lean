# Two-scale locally periodic small-noise diffusion and interaction regimes

For a locally periodic diffusion driven simultaneously by small noise $\sqrt{\varepsilon}$ and rapid spatial oscillation scale $\delta(\varepsilon) \downarrow 0$, the ratio $\varepsilon/\delta$ partitions the large deviation behavior into three distinct regimes.

Let $d \ge 1$, let $T > 0$, let $\varepsilon > 0$ be the small-noise intensity, let $\delta = \delta(\varepsilon) \downarrow 0$ be the fast spatial-oscillation scale, and let $(W_t)_{t \in [0, T]}$ be a standard $d$-dimensional Brownian motion. Consider the **locally periodic multiscale small-noise diffusion** $(X^\varepsilon_t)_{t \in [0, T]}$ on $\mathbb{R}^d$ solving

$$
dX^\varepsilon_t = \left[\frac{\varepsilon}{\delta}\, b\!\left(X^\varepsilon_t, \frac{X^\varepsilon_t}{\delta}\right) + c\!\left(X^\varepsilon_t, \frac{X^\varepsilon_t}{\delta}\right)\right] dt + \sqrt{\varepsilon}\, \sigma\!\left(X^\varepsilon_t, \frac{X^\varepsilon_t}{\delta}\right) dW_t, \qquad X^\varepsilon_0 = x_0 \in \mathbb{R}^d,
$$

with fast phase coordinate $Y^\varepsilon_t := X^\varepsilon_t / \delta \bmod \mathbb{Z}^d \in \mathbb{T}^d$. The coefficients $b, c : \mathbb{R}^d \times \mathbb{T}^d \to \mathbb{R}^d$ and $\sigma : \mathbb{R}^d \times \mathbb{T}^d \to \mathbb{R}^{d \times d}$ are bounded, globally Lipschitz in $(x, y)$, and $1$-periodic in $y$, with $\sigma\sigma^\top$ uniformly nondegenerate ($\sigma\sigma^\top \ge \lambda I_d$, $\lambda > 0$). Under Boué–Dupuis control $u \in \mathcal{A}$, the controlled SDE replaces $c$ by $c + \sigma u$, so the fast phase $Y^\varepsilon_t$ evolves with generator $\frac{\varepsilon}{\delta^2} \mathcal{L}_x^1 + \frac{1}{\delta} (c + \sigma u)\cdot \nabla_y$, where $\mathcal{L}_x^1 = b\cdot\nabla_y + \frac{1}{2}\sigma\sigma^\top : \nabla_y^2$.

The asymptotic ratio $\lim_{\varepsilon \downarrow 0} \varepsilon / \delta(\varepsilon)$ classifies three **multiscale large-deviation regimes**:

1. **Regime 1 ($\varepsilon / \delta \to \infty$, homogenization before large deviations):** the fast diffusion averages out faster than the noise vanishes; under the centering condition $\int_{\mathbb{T}^d} b(x, y)\,\mu_x(dy) = 0$ (where $\mu_x$ is the unique invariant measure of $\mathcal{L}_x^1$ on $\mathbb{T}^d$), and assuming in addition that $b, c, \sigma$ are $C^1$ in $y$ and $C^2$ in $x$ with all partial derivatives continuous and globally bounded, the large deviations match those of the homogenized diffusion.
2. **Regime 2 ($\varepsilon / \delta \to \gamma \in (0, \infty)$, balanced interaction):** small-noise control and fast oscillations interact at the same order, producing a nonlinear ergodic-control Hamiltonian.
3. **Regime 3 ($\varepsilon / \delta \to 0$, large deviations before homogenization):** the noise vanishes faster than the fast scale homogenizes, reducing the fast invariant-measure constraint to the first-order controlled transport operator $(c + \sigma z)\cdot \nabla_y$.

## Depends on

- [Freidlin–Wentzell large deviation principle for small-noise diffusions](../freidlin-wentzell-small-noise-ldp/freidlin-wentzell-ldp-for-small-noise-sdes.md)
- [Boué–Dupuis variational representation for Brownian functionals](../freidlin-wentzell-small-noise-ldp/boue-dupuis-variational-representation.md)

## Proof depends on

- [Freidlin–Wentzell large deviation principle for small-noise diffusions](../freidlin-wentzell-small-noise-ldp/freidlin-wentzell-ldp-for-small-noise-sdes.md)
- [Boué–Dupuis variational representation for Brownian functionals](../freidlin-wentzell-small-noise-ldp/boue-dupuis-variational-representation.md)

## Sources

- P. Dupuis and K. Spiliopoulos, *Large deviations for multiscale diffusion via weak convergence methods*, Stochastic Process. Appl. 122 (2012), 1947–1987, Section 1, Section 2 (Conditions 2.2–2.3, Definition 2.5, Theorem 2.9), Theorem 5.3, and Section 6, [Elsevier](https://doi.org/10.1016/j.spa.2011.12.006), [arXiv:1011.5933v1](https://arxiv.org/abs/1011.5933v1).
- M. I. Freidlin and R. Sowers, *A comparison of homogenization and large deviations, with applications to wavefront propagation*, Stochastic Process. Appl. 82 (1999), 23–52, Section 1, [Elsevier](https://doi.org/10.1016/S0304-4149(99)00003-4).
