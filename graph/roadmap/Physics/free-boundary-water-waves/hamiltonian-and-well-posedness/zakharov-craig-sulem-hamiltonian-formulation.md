# Zakharov–Craig–Sulem Hamiltonian formulation of water waves

Smooth localized solutions of the irrotational free-boundary Euler water-wave equations correspond canonically to solutions of an infinite-dimensional Hamiltonian system in the surface variables $(\eta, \psi)$, closed via the Dirichlet–Neumann operator $G(\eta)$.

**Theorem (Zakharov; Craig–Sulem).** Let $d \ge 1$, $g > 0$, $\sigma \ge 0$, and consider a flat bottom $y = -h$ (or infinite depth) with strip separation $\inf(\eta + h) \ge h_{\min} > 0$. Define the total mechanical energy functional

$$
\mathcal{H}[\eta, \psi] := \frac{1}{2} \int_{\mathbb{R}^d} \psi \, G(\eta)\psi \, dx + \frac{g}{2} \int_{\mathbb{R}^d} \eta^2 \, dx + \sigma \int_{\mathbb{R}^d} \left( \sqrt{1 + |\nabla_x \eta|^2} - 1 \right) dx.
$$

A smooth localized (or spatially periodic) pair $(\eta, \Phi)$ solves the irrotational free-boundary Euler water-wave system if and only if $\Phi$ is the harmonic extension of its surface trace $\psi(t, x) := \Phi(t, x, \eta(t, x))$ and $(\eta, \psi)$ solves the **Zakharov–Craig–Sulem Hamiltonian system**

$$
\partial_t \eta = G(\eta)\psi = \frac{\delta \mathcal{H}}{\delta \psi},
$$

$$
\partial_t \psi = -g\eta + \sigma \nabla_x \cdot \left( \frac{\nabla_x \eta}{\sqrt{1 + |\nabla_x \eta|^2}} \right) - \frac{1}{2}|\nabla_x \psi|^2 + \frac{\left( G(\eta)\psi + \nabla_x \eta \cdot \nabla_x \psi \right)^2}{2\left(1 + |\nabla_x \eta|^2\right)} = -\frac{\delta \mathcal{H}}{\delta \eta}.
$$

Consequently, $(\eta, \psi)$ form canonical Darboux coordinates for the water-wave phase space and $\mathcal{H}[\eta, \psi]$ is conserved along smooth solutions.

## Depends on

- [Irrotational free-boundary Euler water-wave system](incompressible-euler-free-boundary-water-waves.md)
- [Dirichlet–Neumann operator for a free-surface fluid domain](dirichlet-neumann-operator-for-fluid-domains.md)
- [Shape derivative and Taylor expansion of the Dirichlet–Neumann operator](dirichlet-neumann-shape-derivative-and-taylor-expansion.md)
- [Equivalence of Euler–Lagrange and Hamiltonian dynamics](../../classical-mechanics/hamiltonian-and-lagrangian-mechanics/variational-mechanics-and-noether-theory/euler-lagrange-hamilton-equivalence.md)

## Proof depends on

- [Irrotational free-boundary Euler water-wave system](incompressible-euler-free-boundary-water-waves.md)
- [Dirichlet–Neumann operator for a free-surface fluid domain](dirichlet-neumann-operator-for-fluid-domains.md)
- [Shape derivative and Taylor expansion of the Dirichlet–Neumann operator](dirichlet-neumann-shape-derivative-and-taylor-expansion.md)
- [Equivalence of Euler–Lagrange and Hamiltonian dynamics](../../classical-mechanics/hamiltonian-and-lagrangian-mechanics/variational-mechanics-and-noether-theory/euler-lagrange-hamilton-equivalence.md)

## Sources

- V. E. Zakharov, *Stability of periodic waves of finite amplitude on the surface of a deep fluid*, J. Appl. Mech. Tech. Phys. 9(2) (1968), 190–194, [DOI:10.1007/bf00913182](https://doi.org/10.1007/bf00913182).
- W. Craig and C. Sulem, *Numerical simulation of gravity waves*, J. Comput. Phys. 108(1) (1993), 73–83, Section 2, Eqs. (2.4)–(2.6), [DOI:10.1006/jcph.1993.1164](https://doi.org/10.1006/jcph.1993.1164).
- D. Lannes, *The Water Waves Problem: Mathematical Analysis and Asymptotics*, AMS (2013), Section 1.2.1 and Chapter 3, [DOI:10.1090/surv/188](https://doi.org/10.1090/surv/188).
