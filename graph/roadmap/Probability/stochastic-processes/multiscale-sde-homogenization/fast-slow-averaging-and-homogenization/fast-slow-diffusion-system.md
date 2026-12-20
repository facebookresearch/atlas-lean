# Fast–slow multiscale diffusion system

A fast–slow multiscale diffusion system couples a slow state $X^\varepsilon_t \in \mathbb{R}^m$ to a rapidly evolving state $Y^\varepsilon_t$ evolving on the accelerated time scale $t/\varepsilon$ or $t/\varepsilon^2$ as $\varepsilon \downarrow 0$.

Let $\varepsilon > 0$, let $m, n, d_1, d_2 \ge 1$, let $\mathcal{Y}$ be either the flat torus $\mathbb{T}^n = (\mathbb{R}/\mathbb{Z})^n$ or $\mathbb{R}^n$, and let $(W_t, V_t)_{t \ge 0}$ be standard Brownian motions of dimensions $d_1$ and $d_2$ on a common filtered probability space $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, \mathbb{P})$ with constant cross-covariation matrix $\mathbb{E}[dW_t\, dV_t^\top] = R\,dt$ for $R \in \mathbb{R}^{d_1 \times d_2}$ (including independent noises $R = 0$ and the single-process periodic case $d_1 = d_2$, $V_t = W_t$, $R = I$). A **fast–slow multiscale diffusion system** with averaging scaling ($\alpha = 1$) or diffusive scaling ($\alpha = 2$) is the coupled Itô stochastic differential equation

$$
\begin{aligned}
dX^\varepsilon_t &= \left(\varepsilon^{1-\alpha} f_0(X^\varepsilon_t, Y^\varepsilon_t) + f_1(X^\varepsilon_t, Y^\varepsilon_t)\right) dt + \sigma(X^\varepsilon_t, Y^\varepsilon_t)\, dW_t, \\
dY^\varepsilon_t &= \left(\varepsilon^{-\alpha} g_0(X^\varepsilon_t, Y^\varepsilon_t) + \varepsilon^{1-\alpha} g_1(X^\varepsilon_t, Y^\varepsilon_t)\right) dt + \varepsilon^{-\alpha/2} \tau(X^\varepsilon_t, Y^\varepsilon_t)\, dV_t,
\end{aligned}
$$

with initial data $(X^\varepsilon_0, Y^\varepsilon_0) = (x_0, y_0) \in \mathbb{R}^m \times \mathcal{Y}$, where the coefficients $f_0, f_1 : \mathbb{R}^m \times \mathcal{Y} \to \mathbb{R}^m$, $\sigma : \mathbb{R}^m \times \mathcal{Y} \to \mathbb{R}^{m \times d_1}$, $g_0, g_1 : \mathbb{R}^m \times \mathcal{Y} \to \mathbb{R}^n$, and $\tau : \mathbb{R}^m \times \mathcal{Y} \to \mathbb{R}^{n \times d_2}$ are globally Lipschitz in $(x, y)$ (periodic in $y$ when $\mathcal{Y} = \mathbb{T}^n$) with at most linear growth.

For each frozen slow coordinate $x \in \mathbb{R}^m$, the **frozen fast generator** acting on $\varphi \in C^2(\mathcal{Y})$ is

$$
(\mathcal{L}_0^x \varphi)(y) = g_0(x, y) \cdot \nabla_y \varphi(y) + \frac{1}{2} (\tau \tau^\top)(x, y) : \nabla_y^2 \varphi(y).
$$

When $\mathcal{L}_0^x$ admits a unique invariant Borel probability measure $\mu_x(dy)$ on $\mathcal{Y}$ solving $(\mathcal{L}_0^x)^* \mu_x = 0$ weakly, the family $(\mu_x)_{x \in \mathbb{R}^m}$ governs the macroscopic averaging and homogenization limits as $\varepsilon \downarrow 0$.

## Depends on

- [Strong solutions of SDEs with Lipschitz coefficients](../../../stochastic-calculus/sde-lipschitz-exists-unique.md)
- [Multidimensional Brownian motion](../../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Fokker–Planck operator](../../../stochastic-calculus/fokker-planck-equation/fokker-planck-op.md)

## Proof depends on

- [Strong solutions of SDEs with Lipschitz coefficients](../../../stochastic-calculus/sde-lipschitz-exists-unique.md)
- [Multidimensional Brownian motion](../../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Fokker–Planck operator](../../../stochastic-calculus/fokker-planck-equation/fokker-planck-op.md)

## Sources

- G. A. Pavliotis and A. M. Stuart, *Multiscale Methods: Averaging and Homogenization*, Texts in Applied Mathematics 53, Springer (2008), Chapters 10–11, [Springer](https://doi.org/10.1007/978-0-387-73829-1).
- M. I. Freidlin and A. D. Wentzell, *Random Perturbations of Dynamical Systems*, 3rd ed., Grundlehren der mathematischen Wissenschaften 260, Springer (2012), Chapter 7, Section 7.9, [Springer](https://doi.org/10.1007/978-3-642-25847-3).
