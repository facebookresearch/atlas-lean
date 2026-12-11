# Dupuis–Spiliopoulos large deviation principle for multiscale diffusions

In each of the three multiscale scaling regimes, the locally periodic small-noise diffusion $X^\varepsilon$ satisfies a large deviation principle in $C([0, T], \mathbb{R}^d)$ at speed $\varepsilon^{-1}$ whose good rate function is the infimum of quadratic control energy over viable pairs.

Let $T > 0$, let $x_0 \in \mathbb{R}^d$, and let $(X^\varepsilon_t)_{t \in [0, T]}$ be the unique strong solution of the locally periodic multiscale diffusion $dX^\varepsilon_t = [\frac{\varepsilon}{\delta} b(X^\varepsilon_t, X^\varepsilon_t/\delta) + c(X^\varepsilon_t, X^\varepsilon_t/\delta)]\,dt + \sqrt{\varepsilon}\,\sigma(X^\varepsilon_t, X^\varepsilon_t/\delta)\,dW_t$ started at $X^\varepsilon_0 = x_0$, with bounded globally Lipschitz $1$-periodic-in-$y$ coefficients and uniformly nondegenerate $\sigma\sigma^\top$. Assume:

- in Regime 1 ($\varepsilon/\delta \to \infty$), $b, c, \sigma$ are $C^1$ in $y$ and $C^2$ in $x$ with bounded derivatives, and the centering condition $\int_{\mathbb{T}^d} b(x, y)\,\mu_x(dy) = 0$ holds;
- in Regime 3 ($\varepsilon/\delta \to 0$), either $d = 1$, or $c(x, y) = c(y)$ and $\sigma(x, y) = \sigma(y)$ are independent of $x$ for general $d \ge 1$.

**Theorem (Dupuis–Spiliopoulos multiscale LDP).** In Regime $i \in \{1, 2, 3\}$, as $\varepsilon \downarrow 0$ the family $(X^\varepsilon)$ satisfies the large deviation principle in $C([0, T], \mathbb{R}^d)$ at speed $\varepsilon^{-1}$ with good rate function

$$
S^i(\varphi) := \inf_{(\varphi, P) \in \mathcal{V}_{(\lambda_i, \mathcal{L}^i)}} \frac{1}{2} \int_{\mathcal{Z} \times \mathbb{T}^d \times [0, T]} |z|^2\, P(dz\,dy\,dt) = \int_0^T L_i\bigl(\varphi(t), \dot{\varphi}(t)\bigr)\, dt
$$

(with $S^i(\varphi) = +\infty$ if $\varphi$ is not absolutely continuous or $\varphi(0) \neq x_0$). Specifically:

- in **Regime 1**, $L_1(x, \beta) = \frac{1}{2}\bigl(\beta - \bar{c}(x)\bigr)^\top \bar{a}(x)^{-1} \bigl(\beta - \bar{c}(x)\bigr)$ is quadratic with effective drift $\bar{c}(x) = \int_{\mathbb{T}^d} (I_d + \nabla_y \chi) c\,d\mu_x$ and effective diffusion $\bar{a}(x) = \int_{\mathbb{T}^d} (I_d + \nabla_y \chi)\sigma\sigma^\top(I_d + \nabla_y \chi)^\top\,d\mu_x$, equal to the Legendre transform of $H_1(x, p) = \bar{c}(x)\cdot p + \frac{1}{2} p^\top \bar{a}(x) p$;
- in **Regime 2**, $L_2(x, \beta) = L_2^o(x, \beta) := \inf_{(v, \mu) \in \mathcal{A}_{x, \beta}^{2, o}} \frac{1}{2}\int_{\mathbb{T}^d} |v(y)|^2\,\mu(dy)$ (Equation (6.2)), where $\mathcal{A}_{x, \beta}^{2, o}$ is the set of pairs $(v, \mu)$ of a measurable $v : \mathbb{T}^d \to \mathbb{R}^d$ and $\mu \in \mathcal{P}(\mathbb{T}^d)$ with $\int_{\mathbb{T}^d} |v(y)|^2\,\mu(dy) < \infty$, $\int_{\mathbb{T}^d} \mathcal{L}^2_{v(y), x} f(y)\,\mu(dy) = 0$ for all $f \in C^2(\mathbb{T}^d)$, and $\int_{\mathbb{T}^d} \lambda_2(x, y, v(y))\,\mu(dy) = \beta$, is finite, continuous in $(x, \beta)$, and convex and differentiable in $\beta$, and the infimum is attained by an optimal feedback control $\bar{u}_\beta(x, y)$ (continuous in $x$, Lipschitz in $y$) with unique invariant measure $\bar{\mu}(dy \mid x)$ for $\mathcal{L}^2_{\bar{u}_\beta(x, y), x}$ (Theorems 6.1–6.3, Lemma 6.4);
- in **Regime 3** ($d = 1$), for $\beta \neq 0$, $L_3(x, \beta) = \inf_v \bigl\{\frac{1}{2}\int_{\mathbb{T}^1} |v(y)|^2 \frac{\beta}{c(x, y) + \sigma(x, y) v(y)}\,dy : \int_{\mathbb{T}^1} \frac{\beta}{c(x, y) + \sigma(x, y) v(y)}\,dy = 1\bigr\}$ over periodic controls $v$ keeping $c(x, y) + \sigma(x, y) v(y)$ non-vanishing of the same sign as $\beta$.

## Depends on

- [Viable pairs and multiscale local rate functions](viable-pairs-and-multiscale-local-rate-function.md)
- [Boué–Dupuis variational representation for Brownian functionals](../freidlin-wentzell-small-noise-ldp/boue-dupuis-variational-representation.md)
- [Bryc–Varadhan equivalence of Laplace principle and large deviation principle](../freidlin-wentzell-small-noise-ldp/laplace-principle-equivalence-with-large-deviations.md)

## Proof depends on

- [Viable pairs and multiscale local rate functions](viable-pairs-and-multiscale-local-rate-function.md)
- [Boué–Dupuis variational representation for Brownian functionals](../freidlin-wentzell-small-noise-ldp/boue-dupuis-variational-representation.md)
- [Bryc–Varadhan equivalence of Laplace principle and large deviation principle](../freidlin-wentzell-small-noise-ldp/laplace-principle-equivalence-with-large-deviations.md)

## Expansion

Decompose the Dupuis–Spiliopoulos multiscale LDP into five sub-theorems:
1. **Tightness and limit identification of controlled occupation measures:** prove tightness of $(\bar{X}^\varepsilon, P^{\varepsilon, \Delta})$ in $C([0, T], \mathbb{R}^d) \times \mathcal{M}_T$ under uniform $L^2$ control bounds and show every accumulation point is a viable pair in $\mathcal{V}_{(\lambda_i, \mathcal{L}^i)}$ (Theorem 2.8).
2. **Laplace lower bound and level-set compactness:** apply Fatou's lemma and convexity of $|z|^2$ along tight subsequences to obtain the Laplace principle lower bound and compactness of $\{S^i \le M\}$ in all three regimes (Section 4).
3. **Regime 1 recovery of homogenized quadratic action:** solve the periodic cell problem $\mathcal{L}_x^1 \chi = -b$ and construct explicit feedback controls achieving the Laplace upper bound with $L_1(x, \beta)$ (Section 5).
4. **Regime 2 ergodic Bellman PDE and nearly optimal controls:** establish regularity and differentiability of $L_2(x, \beta)$ via the periodic ergodic HJB equation and construct piecewise-smooth controls proving the Laplace upper bound (Section 6).
5. **Regime 3 first-order transport upper bound:** prove the Laplace upper bound via deterministic-averaging controls for $x$-independent coefficients in $\mathbb{R}^d$ and via explicit invariant densities for general $(x, y)$-dependent coefficients in $d = 1$ (Section 7).

## Sources

- P. Dupuis and K. Spiliopoulos, *Large deviations for multiscale diffusion via weak convergence methods*, Stochastic Process. Appl. 122 (2012), 1947–1987, Theorem 2.8, Theorem 2.9, and Sections 5–7 (arXiv:1011.5933v1), [Elsevier](https://doi.org/10.1016/j.spa.2011.12.006), [arXiv:1011.5933v1](https://arxiv.org/abs/1011.5933v1).
- M. I. Freidlin and R. Sowers, *A comparison of homogenization and large deviations, with applications to wavefront propagation*, Stochastic Process. Appl. 82 (1999), 23–52, Theorem 2.2, [Elsevier](https://doi.org/10.1016/S0304-4149(99)00003-4).
