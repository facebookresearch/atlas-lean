# Non-equilibrium steady-state Laplace density of Brownian motion with resetting

Without an absorbing target, one-dimensional Brownian motion under Poisson resetting to $x_0$ at rate $r > 0$ converges to a unique stationary Laplace density $p_{\mathrm{st}}(x) = (\alpha_0 / 2) e^{-\alpha_0 |x - x_0|}$ with $\alpha_0 = \sqrt{r/D}$ and nonzero steady probability currents.

Let $X^{(r)}$ be a one-dimensional diffusion on $\mathbb{R}$ (with no absorbing target) of diffusivity $D > 0$, starting at $x_0 \in \mathbb{R}$ and resetting to $x_0$ at Poisson rate $r > 0$, with free transition density

$$
p_0(x, \tau \mid x_0) = \frac{1}{\sqrt{4\pi D \tau}}\exp\!\left(-\frac{(x - x_0)^2}{4 D \tau}\right) \qquad (\tau > 0).
$$

Set $\alpha_0 = \sqrt{r / D} > 0$.

**Exact Laplace NESS density.** Substituting $p_0$ into the Evans–Majumdar last-renewal equation and taking $t \to \infty$ gives pointwise and $L^1(\mathbb{R})$ convergence $p_r(x, t \mid x_0) \to p_{\mathrm{st}}(x)$, where

$$
p_{\mathrm{st}}(x) = r \int_0^{\infty} \frac{e^{-r \tau - (x - x_0)^2 / (4 D \tau)}}{\sqrt{4\pi D \tau}}\,d\tau = \frac{\alpha_0}{2}\,e^{-\alpha_0 |x - x_0|} \qquad (x \in \mathbb{R}).
$$

**Distributional Fokker–Planck equation and broken detailed balance.** The density $p_{\mathrm{st}}$ is continuous on $\mathbb{R}$ with derivative jump $p_{\mathrm{st}}'(x_0^+) - p_{\mathrm{st}}'(x_0^-) = -r / D$, solving the steady resetting Fokker–Planck equation

$$
D\,p_{\mathrm{st}}''(x) - r\,p_{\mathrm{st}}(x) + r\,\delta(x - x_0) = 0
$$

in $\mathcal{D}'(\mathbb{R})$. Its steady diffusive probability current

$$
J(x) = -D\,p_{\mathrm{st}}'(x) = \frac{r}{2}\operatorname{sgn}(x - x_0)\,e^{-\alpha_0 |x - x_0|} \qquad (x \neq x_0)
$$

is strictly nonzero for every $x \neq x_0$, certifying a genuine non-equilibrium steady state with probability continuously flowing outward from $x_0$ and returning via nonlocal resets.

## Depends on

- [Evans–Majumdar renewal equations for the transition density](../poisson-resetting-and-renewal-theory/evans-majumdar-renewal-equations-for-propagator.md)
- [Fokker–Planck operator](../../../stochastic-calculus/fokker-planck-equation/fokker-planck-op.md)
- [Probability flux of a diffusion](../../../stochastic-calculus/fokker-planck-equation/flux.md)

## Proof depends on

- [Evans–Majumdar renewal equations for the transition density](../poisson-resetting-and-renewal-theory/evans-majumdar-renewal-equations-for-propagator.md)
- [Fokker–Planck operator](../../../stochastic-calculus/fokker-planck-equation/fokker-planck-op.md)

## Sources

- M. R. Evans and S. N. Majumdar, *Diffusion with stochastic resetting*, Phys. Rev. Lett. 106 (2011), 160601, [APS](https://doi.org/10.1103/PhysRevLett.106.160601).
- M. R. Evans, S. N. Majumdar, and G. Schehr, *Stochastic resetting and applications*, J. Phys. A: Math. Theor. 53 (2020), 193001, Sections 2.1–2.3, [IOP](https://doi.org/10.1088/1751-8121/ab7cfe).
