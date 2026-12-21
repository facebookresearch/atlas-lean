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

## Sources

- T. Alazard, N. Burq, and C. Zuily, *On the water-wave equations with surface tension*, Duke Math. J. 158(3) (2011), 413–499, DOI:10.1215/00127094-1345653 (not read; unverified).
- T. Alazard, N. Burq, and C. Zuily, *On the water-wave equations with surface tension*, arXiv:0906.4406v1, Section 1, Theorem 1.1, and Section 6 (not read; unverified); Section 4 for the symbol classes and operator equivalence (not read; unverified).
