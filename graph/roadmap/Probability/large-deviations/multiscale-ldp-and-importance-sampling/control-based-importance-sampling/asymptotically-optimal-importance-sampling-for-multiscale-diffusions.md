# Asymptotically optimal importance sampling for multiscale diffusions

For locally periodic multiscale small-noise diffusions in Regime 1 ($\varepsilon/\delta \to \infty$), combining a macroscopic HJB subsolution $\bar{U}(t, x)$ with the fast-scale cell corrector $\chi(x, y)$ produces provably asymptotically optimal importance sampling schemes.

Consider the locally periodic multiscale small-noise diffusion $dX^\varepsilon_t = [\frac{\varepsilon}{\delta} b(X^\varepsilon_t, X^\varepsilon_t/\delta) + c(X^\varepsilon_t, X^\varepsilon_t/\delta)]\,dt + \sqrt{\varepsilon}\,\sigma(X^\varepsilon_t, X^\varepsilon_t/\delta)\,dW_t$ on $\mathbb{R}^d$ ($X^\varepsilon_0 = x_0$, fast phase $Y^\varepsilon_t = X^\varepsilon_t/\delta \bmod \mathbb{Z}^d \in \mathbb{T}^d$) in Regime 1 ($\varepsilon/\delta \to \infty$), with $b$ and $\sigma$ continuous and bounded together with their partial derivatives up to order 2 in $x$ and order 1 in $y$, $c$ bounded and Lipschitz, $\sigma\sigma^\top$ uniformly nondegenerate, and $\int_{\mathbb{T}^d} b(x, y)\,\mu_x(dy) = 0$ for the unique invariant measure $\mu_x$ of $\mathcal{L}_x^1$ (Conditions 3.1 and 3.2 of Dupuis–Spiliopoulos–Wang), with periodic cell corrector $\chi : \mathbb{R}^d \times \mathbb{T}^d \to \mathbb{R}^d$ solving $\mathcal{L}_x^1 \chi = -b$ (row-wise $d \times d$ Jacobian $(\nabla_y \chi)_{jk} = \partial_{y_k} \chi_j$). Let $g : \mathbb{R}^d \to \mathbb{R}$ be bounded and continuous, and let $\theta(\varepsilon) := \mathbb{E}[\exp(-g(X^\varepsilon_T)/\varepsilon)]$ have large-deviation decay rate $\rho_1 := \lim_{\varepsilon \downarrow 0} (-\varepsilon \log \theta(\varepsilon))$, which exists and equals $\inf\{S_{0T}(\phi) + g(\phi(T)) : \phi(0) = x_0\}$ for the Regime 1 rate function $S_{0T}$ (Section 4 of Dupuis–Spiliopoulos–Wang).

**Theorem (Dupuis–Spiliopoulos–Wang multiscale importance sampling, Regime 1).** Let $\bar{U} \in C^{1,2}([0, T] \times \mathbb{R}^d)$ with uniformly bounded first and second spatial derivatives be a classical subsolution of the effective homogenized HJB equation $\partial_t \bar{U} + \bar{c}(x)\cdot\nabla_x \bar{U} - \frac{1}{2}\langle \nabla_x \bar{U}, \bar{a}(x)\nabla_x \bar{U} \rangle \ge 0$, $\bar{U}(T, x) \le g(x)$, and define the cell-corrected feedback control

$$
v^*(t, x, y) := -\sigma(x, y)^\top \bigl(I_d + \nabla_y \chi(x, y)\bigr)^\top \nabla_x \bar{U}(t, x).
$$

Then the unbiased importance sampling estimator $\hat{\theta}^\varepsilon$ driven by $v^*(t, \bar{X}^\varepsilon_t, \bar{X}^\varepsilon_t/\delta)$ satisfies

$$
\liminf_{\varepsilon \downarrow 0} \bigl(-\varepsilon \log \bar{\mathbb{E}}^\varepsilon[(\hat{\theta}^\varepsilon)^2]\bigr) \ge \bar{U}(0, x_0) + \rho_1,
$$

and is **asymptotically optimal** (decay rate $2\rho_1$) whenever $\bar{U}(0, x_0) = \rho_1$. By contrast, using the naive homogenized control $-\Phi(x)^\top \nabla_x \bar{U}(t, x)$ (with $\Phi\Phi^\top = \bar{a}$) directly on the prelimit multiscale diffusion without the fast corrector factor generally loses asymptotic optimality.

## Depends on

- [Performance guarantee and asymptotic optimality of subsolution importance sampling](asymptotic-optimality-of-subsolution-importance-sampling.md)
- [Dupuis–Spiliopoulos large deviation principle for multiscale diffusions](../multiscale-and-interacting-particle-ldp/dupuis-spiliopoulos-multiscale-ldp.md)

## Proof depends on

- [Performance guarantee and asymptotic optimality of subsolution importance sampling](asymptotic-optimality-of-subsolution-importance-sampling.md)
- [Dupuis–Spiliopoulos large deviation principle for multiscale diffusions](../multiscale-and-interacting-particle-ldp/dupuis-spiliopoulos-multiscale-ldp.md)

## Expansion

Decompose the Dupuis–Spiliopoulos–Wang Regime 1 multiscale importance sampling theorem into four sub-steps:
1. **Multiscale second-moment variational representation:** write $-\varepsilon \log \bar{\mathbb{E}}^\varepsilon[(\hat{\theta}^\varepsilon)^2]$ via the Boué–Dupuis representation as a controlled multiscale stochastic game with fast-scale occupation measures (Section 2.3 and Section 4).
2. **Failure of naive homogenized tilting without corrector:** show that applying the macroscopic control $-\Phi(x)^\top \nabla_x \bar{U}(t, x)$ ($\Phi\Phi^\top = \bar{a}$) directly to the prelimit multiscale SDE loses asymptotic optimality (Section 3.2).
3. **Regime 1 cell-corrected feedback control and tightness:** apply Itô's formula with the periodic cell corrector $\chi(x, y)$ to cancel the $O(\varepsilon/\delta)$ drift terms and establish tightness of controlled occupation measures (Section 4).
4. **Performance lower bound $\bar{U}(0, x_0) + \rho_1$:** pass to the viable-pair limit to prove Theorem 4.1 and deduce asymptotic optimality when $\bar{U}(0, x_0) = \rho_1$ (Section 4).

## Sources

- P. Dupuis, K. Spiliopoulos, and H. Wang, *Importance sampling for multiscale diffusions*, Multiscale Model. Simul. 10 (2012), 1–27, Section 3.2 and Section 4 (Theorem 4.1), [SIAM](https://doi.org/10.1137/110842545), [arXiv:1107.5448v1](https://arxiv.org/abs/1107.5448v1).
- P. Dupuis and K. Spiliopoulos, *Large deviations for multiscale diffusion via weak convergence methods*, Stochastic Process. Appl. 122 (2012), 1947–1987, Section 5, [Elsevier](https://doi.org/10.1016/j.spa.2011.12.006), [arXiv:1011.5933v1](https://arxiv.org/abs/1011.5933v1).
