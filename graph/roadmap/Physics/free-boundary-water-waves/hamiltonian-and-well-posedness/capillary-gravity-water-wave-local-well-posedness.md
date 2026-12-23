# Local well-posedness for gravity–capillary water waves

With positive surface tension, mean curvature provides order-$3/2$ dispersion that removes the Rayleigh–Taylor sign requirement. The theorem below is stated, as on the linked pages, for unit surface tension under the strip-separation condition $\mathbf{H_0}$.

**Theorem (Alazard–Burq–Zuily).** Let $d \ge 1$, $g > 0$ and $s > 2 + d/2$, and set the surface-tension coefficient to one. Let initial data $(\eta_0, \psi_0) \in H^{s + 1/2}(\mathbb{R}^d) \times H^s(\mathbb{R}^d)$ satisfy the [strip-separation condition](surface-strip-separation-condition.md) $\mathbf{H_0}$: the container $\Omega_2$ and the fluid domain $\Omega_0$ are connected, and the closed strip $\{(x, y) : \eta_0(x) - h \le y \le \eta_0(x)\}$ lies in $\Omega_2$ for some $h > 0$. **No** Rayleigh–Taylor sign condition is required.

Then there exists $T > 0$ such that the [water-wave Cauchy problem with unit surface tension](unit-surface-tension-water-wave-cauchy-problem.md) has a unique solution $(\eta, \psi) \in C([0, T]; H^{s + 1/2}(\mathbb{R}^d) \times H^s(\mathbb{R}^d))$ satisfying $\mathbf{H_t}$ for every $t \in [0, T]$, obtained by symmetrizing the system to an order-$3/2$ dispersive paradifferential equation $\partial_t u + T_V \cdot \nabla_x u + \mathrm{i} T_\gamma u = f$ with principal symbol $\gamma(x, \xi) = \sqrt{\lambda(x, \xi) \, \ell(x, \xi)}$, where $\ell(x, \xi)$ is the principal symbol of the linearized mean-curvature operator.

## Depends on

- [Sobolev space of real order](../../../Analysis/function-spaces/fourier-sobolev-spaces/sobolev-space-of-real-order.md)
- [Irrotational free-boundary Euler water-wave system](incompressible-euler-free-boundary-water-waves.md)
- [Dirichlet–Neumann operator for a free-surface fluid domain](dirichlet-neumann-operator-for-fluid-domains.md)
- [Zakharov–Craig–Sulem Hamiltonian formulation of water waves](zakharov-craig-sulem-hamiltonian-formulation.md)
- [Bony paradifferential calculus and Alinhac's good unknown](bony-paradifferential-calculus-and-good-unknown.md)
- [Paralinearization of the Dirichlet–Neumann operator and water-wave system](paralinearization-of-dirichlet-neumann-and-water-waves.md)
- [Strip-separation condition for a free-surface fluid domain](surface-strip-separation-condition.md)
- [Mean curvature of a water-wave surface](mean-curvature-of-a-water-wave-surface.md)
- [Water-wave Cauchy problem with unit surface tension](unit-surface-tension-water-wave-cauchy-problem.md)
- [Local well-posedness for water waves with unit surface tension](unit-surface-tension-water-wave-local-well-posedness.md)
- [Uniqueness for water waves with unit surface tension](unit-surface-tension-water-wave-uniqueness.md)

## Proof depends on

- [Paralinearization of the Dirichlet–Neumann operator and water-wave system](paralinearization-of-dirichlet-neumann-and-water-waves.md)
- [Local well-posedness for water waves with unit surface tension](unit-surface-tension-water-wave-local-well-posedness.md)
- [Uniqueness for water waves with unit surface tension](unit-surface-tension-water-wave-uniqueness.md)

## Expansion

A complete expansion breaks this theorem into: (1) paralinearization of the nonlinear mean-curvature operator $-\nabla_x \cdot (\nabla_x \eta / \sqrt{1 + |\nabla_x \eta|^2}) = T_\ell \eta + R_{\mathrm{curv}}$; (2) paradifferential symmetrization of the $(\eta, U)$ system to order $3/2$ with principal symbol $\gamma = \sqrt{\lambda \ell}$ independent of the sign of $a$; (3) $H^s$ energy estimates for $\partial_t u + T_V \cdot \nabla_x u + \mathrm{i} T_\gamma u = f$ via Gårding/symbolic adjoint bounds; and (4) difference estimates and Bona–Smith regularization yielding existence and uniqueness.

## Sources

- T. Alazard, N. Burq, and C. Zuily, *On the water-wave equations with surface tension*, Duke Math. J. 158(3) (2011), 413–499, Theorem 1.1 (arXiv:0906.4406v1), [DOI:10.1215/00127094-1345653](https://doi.org/10.1215/00127094-1345653).
