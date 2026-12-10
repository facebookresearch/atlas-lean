# Rayleigh–Taylor sign condition for gravity water waves

For smooth irrotational gravity water waves without surface tension over an infinite or flat-bottomed fluid domain, the outward normal derivative of the hydrodynamic pressure at the free surface is strictly negative, ensuring linear hyperbolicity of the Cauchy problem.

**Theorem (Wu; Lannes).** Let $d \ge 1$, $g > 0$, $\sigma = 0$, and let $(\eta, \Phi)$ be a sufficiently smooth, localized solution of the irrotational free-boundary Euler gravity water-wave system in $\Omega_t$ with pressure $P(t, x, y) := -\partial_t \Phi - \frac{1}{2}|\nabla_{x,y}\Phi|^2 - g y$ vanishing on the free surface $y = \eta(t, x)$. Define the **Taylor coefficient** on the free surface by

$$
a(t, x) := -\left. \frac{\partial P}{\partial y} \right|_{y = \eta(t, x)} = g + \left( \partial_t + V \cdot \nabla_x \right) B,
$$

where $(V, B)$ are the horizontal and vertical surface velocity traces. Then:

1. **Superharmonicity of pressure:** Taking the divergence of the Euler momentum equation yields $-\Delta_{x,y} P = |\nabla_{x,y}^2 \Phi|_F^2 \ge 0$ throughout $\Omega_t$, where $|\cdot|_F$ is the Frobenius norm of the Hessian matrix.
2. **Strict positivity (infinite depth or flat bottom):** If the domain has infinite depth ($y < \eta(t, x)$) with $|\nabla_{x,y}\Phi| \to 0$ at infinity, or a flat impermeable bottom $y = -h$ (where $u_y = 0$ implies $\partial_t u_y = \partial_x u_y = 0$ and hence $\partial_y P = -g < 0$), then $P > 0$ throughout $\Omega_t$ and the Hopf boundary-point lemma guarantees the **Rayleigh–Taylor sign condition**

$$
\inf_{x \in \mathbb{R}^d} a(t, x) \ge c_0 > 0.
$$

## Depends on

- [Irrotational free-boundary Euler water-wave system](incompressible-euler-free-boundary-water-waves.md)
- [Dirichlet–Neumann operator for a free-surface fluid domain](dirichlet-neumann-operator-for-fluid-domains.md)

## Proof depends on

- [Irrotational free-boundary Euler water-wave system](incompressible-euler-free-boundary-water-waves.md)
- [Dirichlet–Neumann operator for a free-surface fluid domain](dirichlet-neumann-operator-for-fluid-domains.md)

## Sources

- S. Wu, *Well-posedness in Sobolev spaces of the full water wave problem in 2-D*, Invent. Math. 130(1) (1997), 39–72, Section 3, [DOI:10.1007/s002220050177](https://doi.org/10.1007/s002220050177).
- S. Wu, *Well-posedness in Sobolev spaces of the full water wave problem in 3-D*, J. Amer. Math. Soc. 12(2) (1999), 445–495, Section 4, [DOI:10.1090/s0894-0347-99-00290-8](https://doi.org/10.1090/s0894-0347-99-00290-8).
- D. Lannes, *The Water Waves Problem: Mathematical Analysis and Asymptotics*, AMS (2013), Chapter 4, Section 4.2, [DOI:10.1090/surv/188](https://doi.org/10.1090/surv/188).
