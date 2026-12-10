# Exact mean first-passage time of Brownian motion under Poisson resetting

For one-dimensional Brownian search from $x_0 > 0$ to an absorbing target at $0$ under Poisson resetting to $x_0$ at rate $r > 0$, the Evans–Majumdar renewal equation yields the exact finite mean first-passage time $\mathrm{MFPT}(r) = (e^{\sqrt{r/D}\,x_0} - 1) / r$.

Let $X^{(r)}$ be a one-dimensional Brownian motion with diffusivity $D > 0$ started at $x_0 > 0$, with an absorbing target at $0$, subject to independent Poisson resetting to $x_0$ at rate $r > 0$. Let $T_r = \inf\{t \ge 0 : X_t^{(r)} = 0\}$ be its first-passage time. Substituting the unreset survival Laplace transform

$$
\tilde{q}_0(x_0, r + s) = \frac{1 - e^{-\sqrt{(r + s) / D}\,x_0}}{r + s}
$$

into the Evans–Majumdar renewal formula gives, for every $s \ge 0$,

$$
\tilde{q}_r(x_0, s) = \frac{1 - e^{-\sqrt{(r + s)/D}\,x_0}}{s + r\,e^{-\sqrt{(r + s)/D}\,x_0}}.
$$

Evaluating at $s = 0$ (where the denominator $r\,e^{-\sqrt{r/D}\,x_0}$ is strictly positive for every $r > 0$, $D > 0$, $x_0 > 0$) yields the exact finite mean first-passage time

$$
\mathrm{MFPT}(r) = \mathbb{E}_{x_0}[T_r] = \tilde{q}_r(x_0, 0) = \frac{e^{\sqrt{r / D}\,x_0} - 1}{r} < \infty.
$$

Thus any strictly positive Poisson resetting rate converts the infinite mean first-passage time of unreset 1D Brownian motion into a finite mean search time.

## Depends on

- [Survival probability and Laplace transform of one-dimensional Brownian motion](brownian-half-line-survival-laplace-transform.md)
- [Universal mean first-passage time under Poisson resetting](../poisson-resetting-and-renewal-theory/general-mfpt-under-poisson-resetting.md)

## Proof depends on

- [Survival probability and Laplace transform of one-dimensional Brownian motion](brownian-half-line-survival-laplace-transform.md)
- [Evans–Majumdar renewal equation for survival probability](../poisson-resetting-and-renewal-theory/evans-majumdar-renewal-equation-for-survival.md)
- [Universal mean first-passage time under Poisson resetting](../poisson-resetting-and-renewal-theory/general-mfpt-under-poisson-resetting.md)

## Sources

- M. R. Evans and S. N. Majumdar, *Diffusion with stochastic resetting*, Phys. Rev. Lett. 106 (2011), 160601, [APS](https://doi.org/10.1103/PhysRevLett.106.160601).
- M. R. Evans, S. N. Majumdar, and G. Schehr, *Stochastic resetting and applications*, J. Phys. A: Math. Theor. 53 (2020), 193001, Sections 3.1–3.3, [IOP](https://doi.org/10.1088/1751-8121/ab7cfe).
