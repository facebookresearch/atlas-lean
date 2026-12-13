# One-dimensional Brownian motion in a smooth periodic potential

One-dimensional Brownian motion in a smooth $1$-periodic potential $V$ is the canonical reversible multiscale diffusion on $\mathbb{R}$, with fast coordinate $Y^\varepsilon_t = X^\varepsilon_t / \varepsilon \bmod 1$ on $\mathbb{T}^1$ and Gibbs invariant measure $Z^{-1} e^{-V(y)}\,dy$.

Let $V \in C^\infty(\mathbb{T}^1, \mathbb{R})$ be a smooth $1$-periodic potential ($V(y + 1) = V(y)$ for all $y \in \mathbb{R}$), let $\varepsilon > 0$, and let $(W_t)_{t \ge 0}$ be a standard one-dimensional Brownian motion. The **one-dimensional periodic-potential diffusion** $(X^\varepsilon_t)_{t \ge 0}$ started at $x_0 \in \mathbb{R}$ is the unique strong solution of

$$
dX^\varepsilon_t = -\frac{1}{\varepsilon} V'\!\left(\frac{X^\varepsilon_t}{\varepsilon}\right) dt + \sqrt{2}\, dW_t, \qquad X^\varepsilon_0 = x_0.
$$

Its fast periodic coordinate $Y^\varepsilon_t := X^\varepsilon_t / \varepsilon \bmod 1 \in \mathbb{T}^1$ solves $dY^\varepsilon_t = -\varepsilon^{-2} V'(Y^\varepsilon_t)\,dt + \varepsilon^{-1}\sqrt{2}\,dW_t$, whose unscaled generator acting on $f \in C^2(\mathbb{T}^1)$ is the Sturm–Liouville operator

$$
(\mathcal{L} f)(y) := f''(y) - V'(y) f'(y) = e^{V(y)} \frac{d}{dy}\!\left(e^{-V(y)} f'(y)\right).
$$

Because $V$ is smooth on the compact circle $\mathbb{T}^1$, the partition function $Z := \int_0^1 e^{-V(y)}\,dy$ satisfies $0 < Z < \infty$, and $\mu(dy) := Z^{-1} e^{-V(y)}\,dy$ is the unique invariant probability measure of $\mathcal{L}$ on $\mathbb{T}^1$. Moreover, $\mathcal{L}$ is symmetric in $L^2(\mathbb{T}^1, \mu)$ (zero probability flux, detailed balance) and satisfies the centering condition

$$
\int_0^1 (-V'(y))\, \mu(dy) = \frac{1}{Z} \int_0^1 \frac{d}{dy}\bigl(e^{-V(y)}\bigr)\, dy = \frac{e^{-V(1)} - e^{-V(0)}}{Z} = 0.
$$

## Depends on

- [Fast–slow multiscale diffusion system](../fast-slow-averaging-and-homogenization/fast-slow-diffusion-system.md)
- [Gibbs density](../../../stochastic-calculus/fokker-planck-equation/gibbs.md)
- [The Gibbs density is stationary](../../../stochastic-calculus/fokker-planck-equation/fokker-planck-op-gibbs-eq-zero.md)
- [The Gibbs density has zero flux](../../../stochastic-calculus/fokker-planck-equation/flux-gibbs-eq-zero.md)

## Proof depends on

- [Fast–slow multiscale diffusion system](../fast-slow-averaging-and-homogenization/fast-slow-diffusion-system.md)
- [Gibbs density](../../../stochastic-calculus/fokker-planck-equation/gibbs.md)
- [The Gibbs density is stationary](../../../stochastic-calculus/fokker-planck-equation/fokker-planck-op-gibbs-eq-zero.md)
- [The Gibbs density has zero flux](../../../stochastic-calculus/fokker-planck-equation/flux-gibbs-eq-zero.md)

## Sources

- G. A. Pavliotis and A. M. Stuart, *Multiscale Methods: Averaging and Homogenization*, Texts in Applied Mathematics 53, Springer (2008), Chapter 13, Section 13.6.1, [Springer](https://doi.org/10.1007/978-0-387-73829-1).
- S. Lifson and J. L. Jackson, *On the Self-Diffusion of Ions in a Polyelectrolyte Solution*, J. Chem. Phys. 36 (1962), 2410–2414, [AIP](https://doi.org/10.1063/1.1732899).
