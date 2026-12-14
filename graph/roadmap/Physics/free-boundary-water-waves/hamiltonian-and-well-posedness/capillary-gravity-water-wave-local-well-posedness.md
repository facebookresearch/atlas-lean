# Local well-posedness for gravity–capillary water waves

With positive surface tension $\sigma > 0$, mean curvature provides order-$3/2$ dispersion that removes the Rayleigh–Taylor sign requirement and yields low-regularity local well-posedness in Sobolev spaces $H^{s+1/2} \times H^s$ for $s > 2 + d/2$.

**Theorem (Alazard–Burq–Zuily).** Let $d \ge 1$, $g > 0$, $\sigma > 0$, and $s > 2 + d/2$. Let $O \subseteq \mathbb{R}^d \times \mathbb{R}$ be a connected open fluid container, and let initial data $(\eta_0, \psi_0) \in H^{s + 1/2}(\mathbb{R}^d) \times H^s(\mathbb{R}^d)$ satisfy the uniform strip-separation condition $\{(x, y) : \eta_0(x) - h < y < \eta_0(x)\} \subset \Omega(0)$ for some $h > 0$, with **no** Rayleigh–Taylor sign condition required.

Then there exists $T > 0$ such that the Zakharov–Craig–Sulem gravity–capillary water-wave Cauchy problem has a unique solution $(\eta, \psi) \in C([0, T]; H^{s + 1/2}(\mathbb{R}^d) \times H^s(\mathbb{R}^d))$ preserving strip separation on $[0, T]$, obtained by symmetrizing the system to an order-$3/2$ dispersive paradifferential equation $\partial_t u + T_V \cdot \nabla_x u + \mathrm{i} T_\gamma u = f$ with principal symbol $\gamma(x, \xi) = \sqrt{\sigma \, \lambda(x, \xi) \, \ell(x, \xi)}$, where $\ell(x, \xi)$ is the principal symbol of the linearized mean-curvature operator.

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
- Alazard–Burq–Zuily, in the version read: arXiv:0906.4406v1, Section 3, Lemma 3.25 and Proposition 3.24
- Alazard–Burq–Zuily, in the version read: arXiv:0906.4406v1, Section 4, Proposition 4.8 and Corollary 4.9
- Alazard–Burq–Zuily, in the version read: arXiv:0906.4406v1, Section 5, Proposition 5.2
- Alazard–Burq–Zuily, in the version read: arXiv:0906.4406v1, Section 6, the five-step existence programme and Lemmas 6.3 and 6.4

## Expansion

A complete expansion breaks this theorem into: (1) paralinearization of the nonlinear mean-curvature operator $-\sigma \nabla_x \cdot (\nabla_x \eta / \sqrt{1 + |\nabla_x \eta|^2}) = T_\ell \eta + R_{\mathrm{curv}}$; (2) paradifferential symmetrization of the $(\eta, U)$ system to order $3/2$ with principal symbol $\gamma = \sqrt{\sigma \lambda \ell}$ independent of the sign of $a$; (3) $H^s$ energy estimates for $\partial_t u + T_V \cdot \nabla_x u + \mathrm{i} T_\gamma u = f$ via Gårding/symbolic adjoint bounds; and (4) difference estimates and Bona–Smith regularization yielding existence and uniqueness.
1. Expand the [mean-curvature operator](mean-curvature-of-a-water-wave-surface.md) into the precise paralinearization of Section 3, Lemma 3.25: $H(\eta)=-T_h\eta+f$, with both symbol components and the $L^\infty(0,T;H^{2s-2-d/2})$ remainder estimate. State and close Theorem 3.12 of the version read, which its proof uses. Separately expand Proposition 3.24 for the good unknown, including all coefficient definitions and both remainder bounds.
2. Expand Section 4, Proposition 4.8 and Corollary 4.9. Define the symbol classes $\Sigma^m$, the relation $\sim$, the full Dirichlet–Neumann symbol components, and the correction $p^{(-1/2)}$ of equation (4.18) of the version read. Preserve all lower-order terms in the symmetrizing symbols and state the two-component system.
3. Expand Section 5, Proposition 5.2 as the uniform a priori estimate $M(T)\le C(M_0)+TC(M(T))$, with $0<\varepsilon<1$ and $0<T\le1$, after stating the approximate system (5.5) of the version read. Close its energy-estimate proof dependencies.
4. Expand the five-step existence programme in Section 6: ODE local solvability of the approximate systems, uniform bounds, the weaker-space Cauchy property of Lemma 6.3, identification of the limit, and continuity in the target Sobolev space. State Lemma 6.3 with its threshold $s'<s-3/2$, and state the result of D. Lannes, *Well-posedness of the water-waves equations*, J. Amer. Math. Soc. 18 (2005), 605–654 that this step uses. Complete the [uniqueness result](unit-surface-tension-water-wave-uniqueness.md), including the difference estimates of Lemma 6.4.

Needed for the statement above: justify its passage from the source normalization $\kappa=1$ to arbitrary $\sigma>0$; reconcile its open strip in $\Omega(0)$ with the source's closed strip in $\Omega_2$ and connectedness assumptions; and establish its scalar reduction, symbol convention, and asserted explanation of the absence of a Rayleigh–Taylor sign requirement.

## Sources

- T. Alazard, N. Burq, and C. Zuily, *On the water-wave equations with surface tension*, Duke Math. J. 158(3) (2011), 413–499, Theorem 1.2, [DOI:10.1215/00127094-1345653](https://doi.org/10.1215/00127094-1345653).
