# Local well-posedness for water waves with unit surface tension

Alazard, Burq and Zuily state the following result.

Fix $d\ge 1$, $g>0$, and $s>2+d/2$, and set the surface-tension coefficient to one. Here $H^r(\mathbb{R}^d)$ is the [Sobolev space of order $r$](../../../Analysis/function-spaces/fourier-sobolev-spaces/sobolev-space-of-real-order.md), and $C^0([0,T];X)$ denotes continuous functions from $[0,T]$ to a space $X$. Use the [water-wave Cauchy problem with unit surface tension](unit-surface-tension-water-wave-cauchy-problem.md) and the [domain condition $\mathbf{H_t}$](surface-strip-separation-condition.md).

Let

$$
(\eta_0,\psi_0)\in H^{s+1/2}(\mathbb{R}^d)\times H^s(\mathbb{R}^d)
$$

satisfy $\mathbf{H_0}$. There exists $T>0$ such that the Cauchy problem with these initial data has a unique solution

$$
(\eta,\psi)\in C^0\bigl([0,T];H^{s+1/2}(\mathbb{R}^d)\times H^s(\mathbb{R}^d)\bigr)
$$

satisfying $\mathbf{H_t}$ for every $t\in[0,T]$.

## Depends on

- [The Fourier Sobolev space $H^s(\mathbb R^n)$](../../../Analysis/function-spaces/fourier-sobolev-spaces/sobolev-space-of-real-order.md)
- [Irrotational free-boundary Euler water-wave system](incompressible-euler-free-boundary-water-waves.md)
- [Dirichlet–Neumann operator for a free-surface fluid domain](dirichlet-neumann-operator-for-fluid-domains.md)
- [Zakharov–Craig–Sulem Hamiltonian formulation of water waves](zakharov-craig-sulem-hamiltonian-formulation.md)
- [Strip-separation condition for a free-surface fluid domain](surface-strip-separation-condition.md)
- [Mean curvature of a water-wave surface](mean-curvature-of-a-water-wave-surface.md)
- [Water-wave Cauchy problem with unit surface tension](unit-surface-tension-water-wave-cauchy-problem.md)

## Proof depends on

- [Ellipticity of the water-wave curvature coefficient](ellipticity-of-the-water-wave-curvature-coefficient.md)
- [Bony paradifferential calculus and Alinhac's good unknown](bony-paradifferential-calculus-and-good-unknown.md)
- [Paralinearization of the Dirichlet–Neumann operator and water-wave system](paralinearization-of-dirichlet-neumann-and-water-waves.md)
- [Uniqueness for water waves with unit surface tension](unit-surface-tension-water-wave-uniqueness.md)

## Expansion

- Define the symbol classes $\Sigma^m$ and the equivalence $\sim$ of paradifferential operators.
- Paralinearize the nonlinear mean-curvature operator: $-\nabla_x \cdot (\nabla_x \eta / \sqrt{1 + |\nabla_x \eta|^2}) = T_\ell \eta + R_{\mathrm{curv}}$.
- Symmetrize the $(\eta, U)$ system by paradifferential operators to an order-$3/2$ dispersive equation $\partial_t u + T_V \cdot \nabla_x u + \mathrm{i} T_\gamma u = f$ with principal symbol $\gamma = \sqrt{\lambda \ell}$, where $\ell$ is the principal symbol of the linearized mean-curvature operator; no sign condition on the Taylor coefficient is needed.
- Prove the a priori $H^s$ estimates for this equation mollified by operators $J_\varepsilon$ built from $\gamma$, uniformly in $\varepsilon$: the symmetrized, mollified operator is skew-symmetric up to admissible remainders, by the adjoint rule of the paradifferential calculus and because $J_\varepsilon$ commutes with $T_\gamma$ up to such remainders.
- Obtain existence from the mollified approximate systems: solve them as ordinary differential equations, bound their solutions uniformly in $\varepsilon$, show by estimates of the differences of approximate solutions that they form a Cauchy sequence in a weaker space, and pass to the limit. The page on uniqueness treats only the difference of two solutions of the Cauchy problem itself.

## Sources

- T. Alazard, N. Burq, and C. Zuily, *On the water-wave equations with surface tension*, Duke Math. J. 158(3) (2011), 413–499, DOI:10.1215/00127094-1345653 (not read; unverified).
- T. Alazard, N. Burq, and C. Zuily, *On the water-wave equations with surface tension*, arXiv:0906.4406v1, Section 1, Theorem 1.1, and Section 6 (not read; unverified); Section 4 for the symbol classes and operator equivalence (not read; unverified); for the other steps of the Expansion, Lemma 3.25, p. 21 (mean curvature), Section 4.2 (symmetrization), Proposition 5.2, p. 35 (a priori estimates), and Section 6.1, Lemmas 6.1–6.3, pp. 43–44 (existence) (not read; unverified).
