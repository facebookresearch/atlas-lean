# Averaging principle for fast–slow diffusions

Under uniform ergodicity of the frozen fast diffusion, the slow component of an averaging-scale ($\alpha = 1$) fast–slow diffusion converges weakly on $[0, T]$ to an effective diffusion whose drift and covariance are averaged against the fast invariant measure.

Consider the fast–slow diffusion system on $\mathbb{R}^m \times \mathbb{T}^n$ with $\alpha = 1$, $f_0 \equiv 0$, $g_1 \equiv 0$, and independent Brownian motions $(W_t, V_t)$ ($R = 0$):

$$
\begin{aligned}
dX^\varepsilon_t &= f_1(X^\varepsilon_t, Y^\varepsilon_t)\, dt + \sigma(X^\varepsilon_t, Y^\varepsilon_t)\, dW_t, \\
dY^\varepsilon_t &= \varepsilon^{-1} g_0(X^\varepsilon_t, Y^\varepsilon_t)\, dt + \varepsilon^{-1/2} \tau(X^\varepsilon_t, Y^\varepsilon_t)\, dV_t,
\end{aligned}
$$

starting at $(x_0, y_0) \in \mathbb{R}^m \times \mathbb{T}^n$. Assume $f_1, \sigma, g_0, \tau$ are smooth, bounded with bounded derivatives of all orders, and $1$-periodic in $y \in \mathbb{T}^n$, and assume $\tau \tau^\top(x, y) \ge \lambda I_n$ uniformly for some $\lambda > 0$, so that for each $x \in \mathbb{R}^m$ the frozen fast generator $\mathcal{L}_0^x$ admits a unique smooth invariant probability density $\rho_\infty(x, y)\,dy = \mu_x(dy)$ on $\mathbb{T}^n$. Define the averaged drift and diffusion covariance

$$
\bar{f}(x) := \int_{\mathbb{T}^n} f_1(x, y)\, \mu_x(dy), \qquad \bar{\Sigma}(x) := \int_{\mathbb{T}^n} (\sigma \sigma^\top)(x, y)\, \mu_x(dy),
$$

and let $\bar{\sigma} : \mathbb{R}^m \to \mathbb{R}^{m \times d_1}$ be a globally Lipschitz square root satisfying $\bar{\sigma}(x)\bar{\sigma}(x)^\top = \bar{\Sigma}(x)$.

**Theorem (Khasminskii–Freidlin–Wentzell averaging).** For every finite horizon $T > 0$, as $\varepsilon \downarrow 0$ the law of $(X^\varepsilon_t)_{t \in [0, T]}$ converges weakly in $C([0, T], \mathbb{R}^m)$ to the law of the unique strong solution $(\bar{X}_t)_{t \in [0, T]}$ of the averaged stochastic differential equation

$$
d\bar{X}_t = \bar{f}(\bar{X}_t)\, dt + \bar{\sigma}(\bar{X}_t)\, d\bar{W}_t, \qquad \bar{X}_0 = x_0.
$$

If in addition $\sigma(x, y) = \sigma(x)$ does not depend on $y$, then defining $(\bar{X}_t)_{t \in [0, T]}$ on the same probability space as the unique strong solution of $d\bar{X}_t = \bar{f}(\bar{X}_t)\,dt + \sigma(\bar{X}_t)\,dW_t$ driven by the same Brownian motion $W$ (with $\bar{X}_0 = x_0$), convergence holds in probability uniformly on $[0, T]$: for every $\delta > 0$, $\lim_{\varepsilon \downarrow 0} \mathbb{P}\bigl(\sup_{0 \le t \le T} |X^\varepsilon_t - \bar{X}_t| > \delta\bigr) = 0$.

## Depends on

- [Fast–slow multiscale diffusion system](fast-slow-diffusion-system.md)
- [Solvability of the periodic Poisson cell problem on the torus](poisson-cell-problem-on-the-torus.md)
- [Tightness plus finite-dimensional convergence gives weak convergence](../../../convergence-of-measures/weak-convergence-in-the-space-of-continuous-func/tendsto-continuous-path-of-tight-of-fins.md)

## Proof depends on

- [Fast–slow multiscale diffusion system](fast-slow-diffusion-system.md)
- [Solvability of the periodic Poisson cell problem on the torus](poisson-cell-problem-on-the-torus.md)
- [Tightness plus finite-dimensional convergence gives weak convergence](../../../convergence-of-measures/weak-convergence-in-the-space-of-continuous-func/tendsto-continuous-path-of-tight-of-fins.md)
- [Multidimensional Itô formula and covariation](../../../stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)

## Sources

- G. A. Pavliotis and A. M. Stuart, *Multiscale Methods: Averaging and Homogenization*, Texts in Applied Mathematics 53, Springer (2008), Chapter 10, Sections 10.2–10.5 and Chapter 17, Theorem 17.1, [Springer](https://doi.org/10.1007/978-0-387-73829-1).
- M. I. Freidlin and A. D. Wentzell, *Random Perturbations of Dynamical Systems*, 3rd ed., Springer (2012), Chapter 7, Theorem 7.9.1, [Springer](https://doi.org/10.1007/978-3-642-25847-3).
