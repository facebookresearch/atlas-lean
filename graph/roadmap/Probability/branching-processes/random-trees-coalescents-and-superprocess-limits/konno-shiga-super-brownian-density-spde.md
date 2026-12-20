# Konno-Shiga: one-dimensional super-Brownian motion has a density solving an SPDE

In one dimension, super-Brownian motion has a continuous density that solves a stochastic heat equation with square-root multiplicative white noise.

**Theorem (Konno–Shiga).** Let $X$ be super-Brownian motion on $\mathbb R$ with branching rate $\gamma>0$ started at a finite measure $\mu$. Then almost surely, for every $t>0$, $X_t$ is absolutely continuous with respect to Lebesgue measure, with a density $u(t,x)$ that is jointly continuous on $(0,\infty)\times\mathbb R$. The density is a weak solution of the stochastic partial differential equation

$$\partial_tu=\tfrac12\partial_x^2u+\sqrt{\gamma\,u}\,\dot W,$$

with $\dot W$ a space-time white noise, meaning that for every $\phi\in C_c^\infty(\mathbb R)$ the process $\langle u(t,\cdot),\phi\rangle-\langle\mu,\phi\rangle-\tfrac12\int_0^t\langle u(s,\cdot),\phi''\rangle ds$ equals $\int_0^t\int\phi(x)\sqrt{\gamma u(s,x)}\,W(ds,dx)$; weak solutions with these initial data are unique in law. In dimensions $d\ge2$, $X_t$ is almost surely singular with respect to Lebesgue measure for every $t>0$.

## Expansion

Write the martingale problem of super-Brownian motion and its martingale measure. Represent the process by a Green-function formula with a stochastic integral against the martingale measure. Estimate moments of the smoothed density with heat-kernel bounds and Kolmogorov's criterion to obtain a jointly continuous density in d = 1. Identify the noise by constructing a white noise from the martingale measure, and prove uniqueness in law by duality with the log-Laplace equation.

## Depends on

- [Log-Laplace equation for the finite-type superprocess limit of critical binary branching](../superprocesses/superprocess-log-laplace-equation-for-a-finite-t.md)
- [Space-time white noise](../../stochastic-processes/stochastic-heat-equation-and-kpz/space-time-white-noise-and-walsh-integral.md)

## Proof depends on

- [Existence and uniqueness of Walsh mild solutions to the 1D stochastic heat equation](../../stochastic-processes/stochastic-heat-equation-and-kpz/stochastic-heat-equation-walsh-mild-solution.md)
- [Kolmogorov continuity theorem](../../stochastic-calculus/construction-of-brownian-motion/kolmogorov-continuity-theorem/kolmogorov-continuity-theorem.md)
- [Super-Brownian motion as the scaling limit of branching Brownian particle systems](super-brownian-motion-scaling-limit.md)

## Sources

- N. Konno and T. Shiga, Stochastic partial differential equations for some measure-valued diffusions, Probability Theory and Related Fields 79 (1988), 201-225, <https://doi.org/10.1007/BF00320919>.
