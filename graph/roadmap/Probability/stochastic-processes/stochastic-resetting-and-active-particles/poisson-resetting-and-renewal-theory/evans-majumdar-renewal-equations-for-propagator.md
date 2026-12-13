# Evans–Majumdar renewal equations for the transition density

Conditioning on the last or first Poisson resetting event expresses the transition density of a reset process explicitly in terms of the free propagator, yielding an integral representation of the non-equilibrium steady state as a Laplace transform.

Let $(X_t^{(r)})_{t \ge 0}$ be a stochastic process on $E$ starting at $x_0$ under Poisson resetting to $x_r$ at rate $r > 0$, and suppose the free process admits a measurable transition density $p_0(x, t \mid y)$ with respect to a reference measure $\mu$ on $E$ for all $t > 0$ and $y \in \{x_0, x_r\}$. Then for every $t > 0$ and $\mu$-almost every $x \in E$:

**Last-renewal equation.** Conditioning on the time elapsed $\tau = t - \tau_{N_t}$ since the most recent reset before time $t$ gives

$$
p_r(x, t \mid x_0) = e^{-r t}\,p_0(x, t \mid x_0) + r \int_0^t e^{-r \tau}\,p_0(x, \tau \mid x_r)\,d\tau.
$$

**First-renewal equation.** Conditioning on the time $\tau_1$ of the first reset gives the Volterra integral equation

$$
p_r(x, t \mid x_0) = e^{-r t}\,p_0(x, t \mid x_0) + r \int_0^t e^{-r \tau}\,p_r(x, t - \tau \mid x_r)\,d\tau.
$$

**Non-equilibrium steady state.** As $t \to \infty$, the probability law of $X_t^{(r)}$ converges in total variation to the stationary probability measure $\pi_{\mathrm{st}}$ with $\mu$-density

$$
p_{\mathrm{st}}(x) = r \int_0^{\infty} e^{-r \tau}\,p_0(x, \tau \mid x_r)\,d\tau,
$$

which equals $r$ times the Laplace transform of the free propagator evaluated at $s = r$.

## Depends on

- [Stochastic process under Poisson resetting](poisson-stochastic-resetting-process.md)

## Proof depends on

- [Stochastic process under Poisson resetting](poisson-stochastic-resetting-process.md)
- [Independent Poisson increments of the counting process](../../../point-processes/poisson-processes/has-law-count-increments.md)

## Sources

- M. R. Evans and S. N. Majumdar, *Diffusion with stochastic resetting*, Phys. Rev. Lett. 106 (2011), 160601, [APS](https://doi.org/10.1103/PhysRevLett.106.160601).
- M. R. Evans, S. N. Majumdar, and G. Schehr, *Stochastic resetting and applications*, J. Phys. A: Math. Theor. 53 (2020), 193001, Section 2.2, [IOP](https://doi.org/10.1088/1751-8121/ab7cfe).
