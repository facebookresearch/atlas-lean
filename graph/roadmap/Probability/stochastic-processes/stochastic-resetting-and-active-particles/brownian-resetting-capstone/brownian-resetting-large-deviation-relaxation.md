# Large-deviation relaxation front to the Brownian resetting steady state

On the ballistic scale $x = x_0 + w t$, the transition density of one-dimensional Brownian motion under Poisson resetting exhibits an exact logarithmic decay rate $I(w)$ whose second derivative jumps discontinuously at $|w| = \sqrt{4 D r}$.

Let $p_r(x, t \mid x_0)$ be the transition density of 1D diffusion with diffusivity $D > 0$ started at $x_0 \in \mathbb{R}$ and resetting to $x_r = x_0$ at Poisson rate $r > 0$. By spatial translation invariance of the free Brownian propagator, the Evans–Majumdar last-renewal equation along the ballistic ray $x = x_0 + w t$ ($w \in \mathbb{R}$) reads

$$
p_r(x_0 + w t, t \mid x_0) = e^{-r t}\,p_0(w t, t \mid 0) + r \int_0^t e^{-r \tau}\,p_0(w t, \tau \mid 0)\,d\tau.
$$

Evaluating the integral by Laplace's method after the change of variable $\tau = u t$ ($u \in (0, 1]$) yields, for every $w \in \mathbb{R}$, the exact large-deviation rate function

$$
I(w) = -\lim_{t \to \infty} \frac{1}{t} \ln p_r(x_0 + w t, t \mid x_0) = \begin{cases} \sqrt{\dfrac{r}{D}}\,|w|, & |w| \le \sqrt{4 D r}, \\[10pt] r + \dfrac{w^2}{4 D}, & |w| > \sqrt{4 D r}. \end{cases}
$$

The rate function $I$ is $C^1$ on $\mathbb{R} \setminus \{0\}$, while its second derivative jumps discontinuously from $0$ to $(2D)^{-1}$ at the critical front velocities $w_c = \pm \sqrt{4 D r}$, separating an inner core $|x - x_0| < \sqrt{4 D r}\,t$ relaxed to the Laplace NESS from a transient diffusive exterior.

## Depends on

- [Evans–Majumdar renewal equations for the transition density](../poisson-resetting-and-renewal-theory/evans-majumdar-renewal-equations-for-propagator.md)
- [Non-equilibrium steady-state Laplace density of Brownian motion with resetting](brownian-resetting-ness-laplace-density.md)

## Proof depends on

- [Evans–Majumdar renewal equations for the transition density](../poisson-resetting-and-renewal-theory/evans-majumdar-renewal-equations-for-propagator.md)

## Sources

- S. N. Majumdar, S. Sabhapandit, and G. Schehr, *Dynamical transition in the temporal relaxation of stochastic processes under resetting*, Phys. Rev. E 91 (2015), 052131, Equations (7)–(10), [APS](https://doi.org/10.1103/PhysRevE.91.052131).
- M. R. Evans, S. N. Majumdar, and G. Schehr, *Stochastic resetting and applications*, J. Phys. A: Math. Theor. 53 (2020), 193001, Section 2.5, [IOP](https://doi.org/10.1088/1751-8121/ab7cfe).
