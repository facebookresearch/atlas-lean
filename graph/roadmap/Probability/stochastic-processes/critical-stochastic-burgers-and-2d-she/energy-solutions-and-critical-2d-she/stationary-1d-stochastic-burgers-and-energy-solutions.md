# Stationary energy solutions of the 1D stochastic Burgers equation

An energy solution of the stationary 1D stochastic Burgers equation $\partial_t u = \frac{1}{2}\partial_x^2 u + \lambda \partial_x(u^2) + \partial_x \xi$ is a distribution-valued process with spatial white-noise marginals whose quadratic drift is controlled by an $L^2$-energy bound on mollified squares.

Let $T > 0$, let $\lambda \in \mathbb{R}$, let $\mu$ be spatial white noise on $\mathbb{R}$ (or on $\mathbb{T}^1$ with zero mean), and let $\iota_\varepsilon(x) := \varepsilon^{-1}\iota(x/\varepsilon)$ be a smooth symmetric approximation to the identity. A continuous $\mathcal{S}'(\mathbb{R})$-valued process $(u_t)_{t \in [0, T]}$ is a **stationary energy solution** of the 1D stochastic Burgers equation $\partial_t u = \frac{1}{2}\partial_x^2 u + \lambda \partial_x(u^2) + \partial_x \xi$ if:

1. *(Stationarity.)* For every $t \in [0, T]$, the law of $u_t$ is spatial white noise $\mu$.
2. *(Energy estimate.)* There exists a finite constant $\kappa < \infty$ such that for all $0 \le s < t \le T$, all $0 < \delta < \varepsilon \le 1$, and all $\varphi \in \mathcal{S}(\mathbb{R})$, setting $\mathcal{A}^\varepsilon_{s, t}(\varphi) := \int_s^t \int_{\mathbb{R}} (u_r * \iota_\varepsilon)(x)^2 \varphi'(x)\,dx\,dr$,

$$
\mathbb{E}\!\left[\bigl(\mathcal{A}^\varepsilon_{s, t}(\varphi) - \mathcal{A}^\delta_{s, t}(\varphi)\bigr)^2\right] \le \kappa\, \varepsilon\, (t - s)\, \|\varphi'\|_{L^2(\mathbb{R})}^2.
$$

3. *(Martingale problem and time-reversal symmetry.)* As $\varepsilon \downarrow 0$, $\mathcal{A}^\varepsilon_{0, t}(\varphi)$ converges in $L^2$ to a zero-quadratic-variation additive functional $\mathcal{A}_t(\varphi)$ such that

$$
M_t(\varphi) := u_t(\varphi) - u_0(\varphi) - \frac{1}{2} \int_0^t u_s(\varphi'')\, ds + \lambda \mathcal{A}_t(\varphi)
$$

is a continuous martingale with quadratic variation $\langle M(\varphi) \rangle_t = t \|\varphi'\|_{L^2(\mathbb{R})}^2$. Moreover, the time-reversed process $\hat{u}_t := u_{T - t}$ satisfies the same energy estimate and martingale problem with reversed coupling $-\lambda$ and additive functional $\mathcal{A}_T(\varphi) - \mathcal{A}_{T - t}(\varphi)$ (equivalently $+\lambda$ with $\hat{\mathcal{A}}_t(\varphi) := -(\mathcal{A}_T(\varphi) - \mathcal{A}_{T - t}(\varphi))$).

## Depends on

- [Space-time white noise](../../stochastic-heat-equation-and-kpz/space-time-white-noise-and-walsh-integral.md)
- [Cole–Hopf solution of the 1D Kardar–Parisi–Zhang (KPZ) equation](../../stochastic-heat-equation-and-kpz/cole-hopf-solution-of-the-kpz-equation.md)

## Proof depends on

- [Space-time white noise](../../stochastic-heat-equation-and-kpz/space-time-white-noise-and-walsh-integral.md)
- [Cole–Hopf solution of the 1D Kardar–Parisi–Zhang (KPZ) equation](../../stochastic-heat-equation-and-kpz/cole-hopf-solution-of-the-kpz-equation.md)

## Sources

- P. Gonçalves and M. Jara, *Nonlinear fluctuations of weakly asymmetric interacting particle systems*, Arch. Ration. Mech. Anal. 212 (2014), 597–644, Section 2, Definition 2.1, [Springer](https://doi.org/10.1007/s00205-013-0693-x).
- M. Gubinelli and M. Jara, *Regularization by noise and stochastic Burgers equations*, Stoch. Partial Differ. Equ. Anal. Comput. 1 (2013), 325–350, Section 2, [Springer](https://doi.org/10.1007/s40072-013-0011-5).
