# Local well-posedness for water waves with unit surface tension

Fix $d\ge 1$, $g>0$, and $s>2+d/2$, and set the surface-tension coefficient to one. Here $H^r(\mathbb{R}^d)$ is the [Sobolev space of order $r$](../../../Analysis/function-spaces/fourier-sobolev-spaces/sobolev-space-of-real-order.md), and $C^0([0,T];X)$ denotes continuous functions from $[0,T]$ to a space $X$. Use the [water-wave Cauchy problem with unit surface tension](unit-surface-tension-water-wave-cauchy-problem.md) and the [domain condition $\mathbf{H_t}$](surface-strip-separation-condition.md).

**Theorem.** Let

$$
(\eta_0,\psi_0)\in H^{s+1/2}(\mathbb{R}^d)\times H^s(\mathbb{R}^d)
$$

satisfy $\mathbf{H_0}$. There exists $T>0$ such that the Cauchy problem with these initial data has a unique solution

$$
(\eta,\psi)\in C^0\bigl([0,T];H^{s+1/2}(\mathbb{R}^d)\times H^s(\mathbb{R}^d)\bigr)
$$

satisfying $\mathbf{H_t}$ for every $t\in[0,T]$.

## Depends on

- [Sobolev space of real order](../../../Analysis/function-spaces/fourier-sobolev-spaces/sobolev-space-of-real-order.md)
- [Irrotational free-boundary Euler water-wave system](incompressible-euler-free-boundary-water-waves.md)
- [Dirichlet–Neumann operator for a free-surface fluid domain](dirichlet-neumann-operator-for-fluid-domains.md)
- [Zakharov–Craig–Sulem Hamiltonian formulation of water waves](zakharov-craig-sulem-hamiltonian-formulation.md)
- [Strip-separation condition for a free-surface fluid domain](surface-strip-separation-condition.md)
- [Mean curvature of a water-wave surface](mean-curvature-of-a-water-wave-surface.md)
- [Water-wave Cauchy problem with unit surface tension](unit-surface-tension-water-wave-cauchy-problem.md)

## Proof depends on

- [Bony paradifferential calculus and Alinhac's good unknown](bony-paradifferential-calculus-and-good-unknown.md)
- [Paralinearization of the Dirichlet–Neumann operator and water-wave system](paralinearization-of-dirichlet-neumann-and-water-waves.md)
- [Uniqueness for water waves with unit surface tension](unit-surface-tension-water-wave-uniqueness.md)
- Alazard–Burq–Zuily, in the version read: arXiv:0906.4406v1, Section 3, Lemma 3.25 and Proposition 3.24
- Alazard–Burq–Zuily, in the version read: arXiv:0906.4406v1, Section 4, Proposition 4.8 and Corollary 4.9
- Alazard–Burq–Zuily, in the version read: arXiv:0906.4406v1, Section 5, Proposition 5.2
- Alazard–Burq–Zuily, in the version read: arXiv:0906.4406v1, Section 6, the five-step existence programme and Lemma 6.3

## Expansion

State the approximate system (5.5) of the version read, its ODE local-solvability argument, and the uniform estimate of Proposition 5.2. Complete the Cauchy argument of Lemma 6.3, with its threshold $s'<s-3/2$, identification of the limit as a solution, and continuity in $H^{s+1/2}\times H^s$. State the result of D. Lannes, *Well-posedness of the water-waves equations*, J. Amer. Math. Soc. 18 (2005), 605–654, that Section 6 uses. Complete the proof of the [uniqueness lemma](unit-surface-tension-water-wave-uniqueness.md).

The proof ingredients of Sections 3–5 also require separate precise statements and proof dependencies: Theorem 3.12 of the version read, used in the proof of Lemma 3.25, the full symbols and remainder estimates of Proposition 3.24, the lower-order symbol corrections and operator equivalence in Proposition 4.8, Corollary 4.9, and the proof of Proposition 5.2.

## Sources

- T. Alazard, N. Burq, and C. Zuily, *On the water-wave equations with surface tension*, Duke Math. J. 158(3) (2011), 413–499, [DOI:10.1215/00127094-1345653](https://doi.org/10.1215/00127094-1345653); in the version read: arXiv:0906.4406v1, Section 1, Theorem 1.1, and Section 6.
