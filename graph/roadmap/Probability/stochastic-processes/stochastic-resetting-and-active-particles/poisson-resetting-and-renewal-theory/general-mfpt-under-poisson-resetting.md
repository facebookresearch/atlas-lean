# Universal mean first-passage time under Poisson resetting

For any stochastic completion time $T_0$ with positive probability of finishing, Poisson restarting at rate $r > 0$ renders the mean completion time strictly finite and equal to $(1 - \mathbb{E}[e^{-r T_0}]) / (r\,\mathbb{E}[e^{-r T_0}])$.

Let $T_0$ be a $(0, \infty]$-valued first-passage (or completion) time with $\mathbb{P}(T_0 < \infty) > 0$, survival function $Q_0(t) = \mathbb{P}(T_0 > t)$, and Laplace transform $\tilde{f}_0(r) = \mathbb{E}[e^{-r T_0}\mathbf{1}_{\{T_0 < \infty\}}]$. Suppose the process is restarted identically ($x_r = x_0$) at the arrival times of an independent Poisson process of rate $r > 0$, yielding completion time $T_r$. For every $r > 0$, $\tilde{f}_0(r) \in (0, 1)$, $\tilde{q}_0(r) = (1 - \tilde{f}_0(r)) / r$, and the mean first-passage time $\mathbb{E}[T_r] = \int_0^{\infty} Q_r(t)\,dt$ is strictly finite and satisfies

$$
\mathbb{E}[T_r] = \frac{\tilde{q}_0(r)}{1 - r\,\tilde{q}_0(r)} = \frac{1 - \tilde{f}_0(r)}{r\,\tilde{f}_0(r)}.
$$

More generally, when the initial state $x_0$ differs from the resetting state $x_r$ (with $\mathbb{P}_{x_r}(T_0 < \infty) > 0$),

$$
\mathbb{E}_{x_0}[T_r] = \frac{1 - \tilde{f}_0(x_0, r)}{r\,\tilde{f}_0(x_r, r)} < \infty
$$

for every $r > 0$, even when $\mathbb{E}_{x_0}[T_0] = +\infty$ or $\mathbb{P}_{x_0}(T_0 = \infty) > 0$.

## Depends on

- [Evans–Majumdar renewal equation for survival probability](evans-majumdar-renewal-equation-for-survival.md)

## Proof depends on

- [Evans–Majumdar renewal equation for survival probability](evans-majumdar-renewal-equation-for-survival.md)

## Sources

- S. Reuveni, *Optimal stochastic restart renders fluctuations in first passage times universal*, Phys. Rev. Lett. 116 (2016), 170601, Equation (2), [APS](https://doi.org/10.1103/PhysRevLett.116.170601).
- A. Pal and S. Reuveni, *First passage under restart*, Phys. Rev. Lett. 118 (2017), 030603, Equation (4), [APS](https://doi.org/10.1103/PhysRevLett.118.030603).
- M. R. Evans, S. N. Majumdar, and G. Schehr, *Stochastic resetting and applications*, J. Phys. A: Math. Theor. 53 (2020), 193001, Section 3.1, [IOP](https://doi.org/10.1088/1751-8121/ab7cfe).
