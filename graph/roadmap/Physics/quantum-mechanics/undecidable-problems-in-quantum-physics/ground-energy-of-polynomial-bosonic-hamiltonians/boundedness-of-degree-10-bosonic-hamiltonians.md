# Lower boundedness of degree-10 bosonic Hamiltonians is undecidable

No algorithm decides whether a polynomial of degree 10 or more in the position and momentum operators of finitely many bosonic modes has spectrum bounded below; the problem is co-RE-hard.

**Theorem (Chabaud, Joseph, Mehraban and Motamedi).** There is a constant $C$ such that, for every $d\ge10$, the boundedness problem $\mathsf{HBound}^d_{\mathcal H}$ for [polynomial bosonic Hamiltonians](polynomial-bosonic-hamiltonians.md) of degree $d$ with coefficients bounded by $C$, deciding whether $H$ is bounded below over all states, is undecidable; it is $\mathbf{co}$-$\mathbf{RE}$-hard (Corollary 5.2 of arXiv:2410.04274v3, stated with the coefficient bound of its Definitions 5.2 and 5.3).

By contrast, boundedness is decidable in polynomial time for Gaussian Hamiltonians (degree $2$), and for degree $4$ it is $\mathbf{co}$-$\mathbf{NP}$-hard, by a reduction from matrix copositivity; the source leaves the precise complexity of boundedness open, conjecturing co-QMA-hardness, and asks whether its sound algorithm for degree $4$ has analogues for degrees above $4$.

## Depends on

- [Polynomial bosonic Hamiltonians and their ground-energy problems](polynomial-bosonic-hamiltonians.md)
- [Co-recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Polynomial-time reduction between promise problems](../../../../TheoryOfComputation/randomized-and-quantum-complexity/quantum-complexity-classes-and-hamiltonians/local-hamiltonian-problem/promise-reduces.md)
- [The class coNP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)

## Proof depends on

- [The ground energy of degree-8 bosonic Hamiltonians is undecidable](ground-energy-of-degree-8-bosonic-hamiltonians.md)
- [Eigenvalues $m=0,1,\ldots$ of the one-mode number operator on Hermite functions (oscillator energies $2m+1$ at unit frequency)](../../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/cartesian-hermite-eigenbases/energy-of-each-hermite-factor.md)
- [Orthonormality of the Cartesian oscillator eigenstates](../../harmonic-oscillator-eigenstates/eigenstates-orthonormal-of-one-dim.md)
- [The finite span of the unit-width Hermite functions](../../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/cartesian-hermite-eigenbases/finite-span-of-hermite-gaussian-factors.md)
- [Density of polynomial multiples of a Gaussian in Euclidean space](../../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/cartesian-hermite-eigenbases/density-of-polynomial-gaussians-in-euclidean-space.md)
- [Essential self-adjointness of a symmetric operator with an orthonormal eigenbasis in its domain](../../../../Analysis/operator-theory/spectral-theory/partial-hilbert-operators/essential-self-adjointness-from-an-orthonormal-eigenbasis.md)

## Sources

- U. Chabaud, M. Joseph, S. Mehraban and A. Motamedi, "Bosonic quantum computational complexity", *Quantum* 10, 2110, 2026, doi:[10.22331/q-2026-05-20-2110](https://doi.org/10.22331/q-2026-05-20-2110); read in arXiv:2410.04274v3 ([arXiv](https://arxiv.org/abs/2410.04274v3)), whose numbering is used: Definitions 5.2 and 5.3, Corollary 5.2 with its proof, Theorem 5.2 (co-NP-hardness for degree 4), Theorem 5.1 (Gaussian case), and the open questions of Section 1.2.2.
