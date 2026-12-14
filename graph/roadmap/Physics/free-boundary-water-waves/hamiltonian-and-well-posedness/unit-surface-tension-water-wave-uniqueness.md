# Uniqueness for water waves with unit surface tension

Fix $d\ge 1$, $g>0$, and $s>2+d/2$, and set the surface-tension coefficient to one. Let $T>0$. Here $H^r(\mathbb{R}^d)$ is the [Sobolev space of order $r$](../../../Analysis/function-spaces/fourier-sobolev-spaces/sobolev-space-of-real-order.md), and $C^0([0,T];X)$ denotes continuous functions from $[0,T]$ to a space $X$. Use the [water-wave Cauchy problem with unit surface tension](unit-surface-tension-water-wave-cauchy-problem.md) and the [domain condition $\mathbf{H_t}$](surface-strip-separation-condition.md).

**Lemma.** Let

$$
(\eta_j,\psi_j)\in C^0\bigl([0,T];H^{s+1/2}(\mathbb{R}^d)\times H^s(\mathbb{R}^d)\bigr),\qquad j\in\{1,2\},
$$

be two solutions with the same initial data, both satisfying $\mathbf{H_t}$ for every $t\in[0,T]$. Then

$$
(\eta_1,\psi_1)=(\eta_2,\psi_2)\quad\text{on }[0,T].
$$

## Depends on

- [Sobolev space of real order](../../../Analysis/function-spaces/fourier-sobolev-spaces/sobolev-space-of-real-order.md)
- [Irrotational free-boundary Euler water-wave system](incompressible-euler-free-boundary-water-waves.md)
- [Dirichlet–Neumann operator for a free-surface fluid domain](dirichlet-neumann-operator-for-fluid-domains.md)
- [Zakharov–Craig–Sulem Hamiltonian formulation of water waves](zakharov-craig-sulem-hamiltonian-formulation.md)
- [Strip-separation condition for a free-surface fluid domain](surface-strip-separation-condition.md)
- [Mean curvature of a water-wave surface](mean-curvature-of-a-water-wave-surface.md)
- [Water-wave Cauchy problem with unit surface tension](unit-surface-tension-water-wave-cauchy-problem.md)

## Proof depends on

- Alazard–Burq–Zuily, in the version read: arXiv:0906.4406v1, Section 6, proof of Lemma 6.4 and the difference estimate for two solutions

## Expansion

Complete the difference estimate and every proof dependency used in the proof of Lemma 6.4.

## Sources

- T. Alazard, N. Burq, and C. Zuily, *On the water-wave equations with surface tension*, Duke Math. J. 158(3) (2011), 413–499, [DOI:10.1215/00127094-1345653](https://doi.org/10.1215/00127094-1345653); in the version read: arXiv:0906.4406v1, Section 6, Lemma 6.4.
