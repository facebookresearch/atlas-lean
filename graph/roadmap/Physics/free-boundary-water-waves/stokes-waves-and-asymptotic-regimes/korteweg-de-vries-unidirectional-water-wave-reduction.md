# Korteweg–de Vries unidirectional shallow-water reduction and solitary waves

Restricting the one-dimensional Boussinesq shallow-water scaling regime $\varepsilon = \mu \ll 1$ to right-moving waves in the moving frame $\xi = x - t$, $\tau = \varepsilon t$ yields the Korteweg–de Vries equation with an exact one-parameter family of $\operatorname{sech}^2$ solitary waves.

**Theorem.** Consider the one-dimensional dimensionless shallow-water Boussinesq regime with $\varepsilon = \mu \ll 1$ (surface elevation $\eta$, velocity $u = \partial_x \psi$, linear wave speed $c_0 = \sqrt{gh}$ normalized to $1$). Passing to the right-going co-moving frame $\xi = x - t$ and slow evolution time $\tau = \varepsilon t$, expanding $\eta = \eta_0(\xi, \tau) + \varepsilon \eta_1(\xi, \tau) + O(\varepsilon^2)$ and $u = \eta_0(\xi, \tau) + \varepsilon u_1(\xi, \tau) + O(\varepsilon^2)$ yields:

1. **Unidirectional KdV solvability equation:** Eliminating secular growth in the $O(\varepsilon)$ correction $(\eta_1, u_1)$ forces the leading elevation profile $\eta_0(\xi, \tau)$ to satisfy the **Korteweg–de Vries (KdV) equation**

$$
\partial_\tau \eta_0 + \frac{3}{2} \eta_0 \partial_\xi \eta_0 + \frac{1}{6} \partial_\xi^3 \eta_0 = 0
$$

(in physical variables with depth $h > 0$ and gravity $g > 0$, $\partial_t \eta + c_0 \partial_x \eta + \frac{3 c_0}{2 h}\eta \partial_x \eta + \frac{c_0 h^2}{6}\partial_x^3 \eta = 0$ where $c_0 = \sqrt{gh}$).

2. **Exact solitary-wave family:** For every positive amplitude $A > 0$, the smooth localized traveling wave

$$
\eta_0(\xi, \tau) = A \operatorname{sech}^2\left( \frac{\sqrt{3 A}}{2} \left( \xi - \frac{A}{2}\tau \right) \right)
$$

is an exact classical solution of the normalized KdV equation on $\mathbb{R} \times \mathbb{R}$, propagating faster than the linear shallow-water speed $c_0$ by a velocity shift proportional to $A$.

## Depends on

- [Shallow-water Boussinesq scaling regime for water waves](shallow-water-boussinesq-scaling-regime.md)
- [The shallow-water wave speed is positive and squares to g H](../../../EarthScience/geophysical-fluid-dynamics/linear-shallow-water-waves/shallow-water-wave-speed.md)
- [Fourier solution of the Airy equation](../../../Analysis/partial-differential-equations/airy-equation-and-kato-smoothing/airy-solution.md)

## Proof depends on

- [Shallow-water Boussinesq scaling regime for water waves](shallow-water-boussinesq-scaling-regime.md)
- [The shallow-water wave speed is positive and squares to g H](../../../EarthScience/geophysical-fluid-dynamics/linear-shallow-water-waves/shallow-water-wave-speed.md)

## Sources

- D. Lannes, *The Water Waves Problem: Mathematical Analysis and Asymptotics*, AMS (2013), Chapter 7, Section 7.1, [DOI:10.1090/surv/188](https://doi.org/10.1090/surv/188).
- G. B. Whitham, *Linear and Nonlinear Waves*, Wiley-Interscience (1974; repr. 1999), Chapter 13, Sections 13.11–13.12, [DOI:10.1002/9781118032954](https://doi.org/10.1002/9781118032954).
