# Irrotational free-boundary Euler water-wave system

The free-boundary water-wave problem models an inviscid, incompressible, irrotational fluid bounded below by an impermeable bed and above by a moving free surface evolving under gravity and optional surface tension.

Let $d \ge 1$, let $g > 0$ be gravitational acceleration, let $\sigma \ge 0$ be the surface-tension coefficient divided by constant fluid density $\rho > 0$, and let $O \subseteq \mathbb{R}^d \times \mathbb{R}$ be a connected open fluid container (for instance, infinite depth $O = \mathbb{R}^d \times \mathbb{R}$, flat bottom $O = \mathbb{R}^d \times (-h, \infty)$ for $h > 0$, or variable smooth bottom $y > b(x)$). For a time-dependent free-surface elevation $\eta : \mathbb{R}^d \times I \to \mathbb{R}$ such that the fluid domain

$$
\Omega_t := \{ (x, y) \in O : y < \eta(t, x) \}
$$

contains a uniform strip $\{(x, y) : \eta(t, x) - h_{\min} < y < \eta(t, x)\}$ for some $h_{\min} > 0$, a pair $(\eta, \Phi)$ with velocity potential $\Phi(\cdot, \cdot, t) : \Omega_t \to \mathbb{R}$ (fluid velocity $\mathbf{u} = \nabla_{x,y} \Phi$) solves the **irrotational free-boundary Euler water-wave system** on $I$ if:

1. **Incompressibility in the bulk:** $\Delta_{x,y} \Phi = 0$ in $\Omega_t$.
2. **Impermeable bottom:** $\partial_{\mathbf{n}_b} \Phi = 0$ on the bottom $\Gamma = \partial O$ (or $|\nabla_{x,y}\Phi(x, y, t)| \to 0$ as $y \to -\infty$ in infinite depth).
3. **Kinematic free-surface condition:**

$$
\partial_t \eta = \partial_y \Phi - \nabla_x \eta \cdot \nabla_x \Phi \qquad \text{on } y = \eta(t, x).
$$

4. **Dynamic unsteady Bernoulli free-surface condition:**

$$
\partial_t \Phi + \frac{1}{2}|\nabla_{x,y} \Phi|^2 + g \eta - \sigma \nabla_x \cdot \left( \frac{\nabla_x \eta}{\sqrt{1 + |\nabla_x \eta|^2}} \right) = 0 \qquad \text{on } y = \eta(t, x),
$$

where the capillary term vanishes for pure gravity water waves ($\sigma = 0$).

## Depends on

- [The vorticity equation of an ideal incompressible fluid](../../fluid-mechanics/inviscid-flow/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)

## Proof depends on

None.

## Sources

- D. Lannes, *The Water Waves Problem: Mathematical Analysis and Asymptotics*, Mathematical Surveys and Monographs 188, American Mathematical Society (2013), Chapter 1, Sections 1.1–1.2, [DOI:10.1090/surv/188](https://doi.org/10.1090/surv/188).
- W. Craig and C. Sulem, *Numerical simulation of gravity waves*, J. Comput. Phys. 108(1) (1993), 73–83, Section 2, [DOI:10.1006/jcph.1993.1164](https://doi.org/10.1006/jcph.1993.1164).
