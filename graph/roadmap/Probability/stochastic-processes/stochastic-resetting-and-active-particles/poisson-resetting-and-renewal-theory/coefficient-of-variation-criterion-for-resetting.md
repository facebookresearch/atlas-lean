# Coefficient-of-variation criterion for resetting advantage

Whenever an unreset completion time $T_0$ has finite second moment and coefficient of variation strictly exceeding one ($\mathrm{CV} = \sigma(T_0)/\mathbb{E}[T_0] > 1$), introducing a sufficiently small Poisson resetting rate strictly reduces the mean completion time.

Let $T_0$ be a strictly positive random variable with finite second moment $m_2 = \mathbb{E}[T_0^2] < \infty$, positive mean $m_1 = \mathbb{E}[T_0] > 0$, and squared coefficient of variation

$$
\mathrm{CV}^2 = \frac{\operatorname{Var}(T_0)}{\mathbb{E}[T_0]^2} = \frac{m_2}{m_1^2} - 1.
$$

For the identically restarted completion time $T_r$ under Poisson resetting at rate $r > 0$, the mean first-passage time is right-differentiable at $r = 0^+$ with

$$
\mathbb{E}[T_r] = m_1 + \frac{m_1^2}{2}\bigl(1 - \mathrm{CV}^2\bigr)\,r + o(r) \qquad (r \to 0^+).
$$

**Sufficiency for resetting speedup.** If $\mathrm{CV}^2 > 1$, then $\left.\frac{d}{dr}\mathbb{E}[T_r]\right|_{r = 0^+} < 0$, so there exists $r_0 > 0$ such that $\mathbb{E}[T_r] < \mathbb{E}[T_0]$ for all $r \in (0, r_0)$.

**Local optimality of $r = 0$.** If $\mathrm{CV}^2 < 1$, then $\left.\frac{d}{dr}\mathbb{E}[T_r]\right|_{r = 0^+} > 0$, so $r = 0$ is a strict local minimum of $r \mapsto \mathbb{E}[T_r]$ on $[0, \infty)$ (though not necessarily the global minimum).

## Depends on

- [Universal mean first-passage time under Poisson resetting](general-mfpt-under-poisson-resetting.md)

## Proof depends on

- [Universal mean first-passage time under Poisson resetting](general-mfpt-under-poisson-resetting.md)

## Sources

- A. Pal and S. Reuveni, *First passage under restart*, Phys. Rev. Lett. 118 (2017), 030603, Equation (10), [APS](https://doi.org/10.1103/PhysRevLett.118.030603).
- A. Pal and V. V. Prasad, *Landau-like expansion for phase transitions in stochastic resetting*, Phys. Rev. Research 1 (2019), 032001, paragraph "Physical meaning of the coefficients", [APS](https://doi.org/10.1103/PhysRevResearch.1.032001).
