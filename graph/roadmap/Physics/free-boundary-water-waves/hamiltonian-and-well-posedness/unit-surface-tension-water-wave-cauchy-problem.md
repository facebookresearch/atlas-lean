# Water-wave Cauchy problem with unit surface tension

Let $d\ge 1$, let $g>0$ be the acceleration of gravity, and set the surface-tension coefficient $\kappa=1$. Let $\eta(t,x)$ be the free-surface elevation and $\psi(t,x)$ the surface trace of the velocity potential in the [Zakharov–Craig–Sulem formulation](zakharov-craig-sulem-hamiltonian-formulation.md), with $x\in\mathbb{R}^d$. Use the fluid domain $\Omega_t$ of the [strip-separation condition](surface-strip-separation-condition.md). Let $G(\eta)$ be the [Dirichlet–Neumann operator](dirichlet-neumann-operator-for-fluid-domains.md), and let $H(\eta)$ be the [mean-curvature operator](mean-curvature-of-a-water-wave-surface.md). Write $\nabla_x=(\partial_{x_i})_{1\le i\le d}$, with Euclidean norm $|\cdot|$ and inner product $\cdot$.

**Definition.** The Cauchy problem with initial data $(\eta_0,\psi_0)$ consists of the system

$$
\begin{aligned}
\partial_t\eta-G(\eta)\psi&=0,\\
\partial_t\psi+g\eta-H(\eta)+\frac12|\nabla_x\psi|^2
-\frac12\frac{(\nabla_x\eta\cdot\nabla_x\psi+G(\eta)\psi)^2}{1+|\nabla_x\eta|^2}&=0,
\end{aligned}
$$

with $\eta(0,x)=\eta_0(x)$ and $\psi(0,x)=\psi_0(x)$.

## Depends on

- [Irrotational free-boundary Euler water-wave system](incompressible-euler-free-boundary-water-waves.md)
- [Dirichlet–Neumann operator for a free-surface fluid domain](dirichlet-neumann-operator-for-fluid-domains.md)
- [Zakharov–Craig–Sulem Hamiltonian formulation of water waves](zakharov-craig-sulem-hamiltonian-formulation.md)
- [Strip-separation condition for a free-surface fluid domain](surface-strip-separation-condition.md)
- [Mean curvature of a water-wave surface](mean-curvature-of-a-water-wave-surface.md)

## Sources

- T. Alazard, N. Burq, and C. Zuily, *On the water-wave equations with surface tension*, Duke Math. J. 158(3) (2011), 413–499, [DOI:10.1215/00127094-1345653](https://doi.org/10.1215/00127094-1345653); in the version read: arXiv:0906.4406v1, Section 1, normalization $\kappa=1$ and the water-wave system.
