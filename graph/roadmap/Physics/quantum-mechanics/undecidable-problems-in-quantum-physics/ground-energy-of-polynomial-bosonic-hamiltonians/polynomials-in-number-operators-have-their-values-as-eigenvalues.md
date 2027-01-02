# Polynomials in the number operators have the values of the polynomial as eigenvalues

Let $n\ge1$, let $Q\in\mathbb Z[x_1,\dots,x_n]$, and let $N_1,\dots,N_n$ be the number operators of $n$ [bosonic modes](polynomial-bosonic-hamiltonians.md) on the [Schwartz space](../../../../Analysis/distributions/tempered-distributions/definitions-and-examples/schwartz-space.md) $\mathcal S$. The operators $N_j$ commute on $\mathcal S$, so $H_Q=Q(N_1,\dots,N_n)$ is an operator on $\mathcal S$. For $\boldsymbol x\in\mathbb Z_+^n$ let $h_{\boldsymbol x}(s)=h_{x_1,1}(s_1)\cdots h_{x_n,1}(s_n)$, where $h_{m,1}$ is the normalized one-variable Hermite function of order $m$ at unit frequency, as on the [scaled Cartesian Hermite products](../../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/cartesian-hermite-eigenbases/scaled-cartesian-hermite-products.md) page. Then $H_Q h_{\boldsymbol x}=Q(\boldsymbol x)\,h_{\boldsymbol x}$ for every $\boldsymbol x\in\mathbb Z_+^n$, the operator $H_Q$ is [essentially self-adjoint](../../../../Analysis/operator-theory/symmetric-and-closed-unbounded-operators/essentially-self-adjoint-operator-and-core.md) on $\mathcal S$, and

$$
\inf\{\langle\psi|H_Q|\psi\rangle : \psi\in\mathcal S,\ \|\psi\|=1\}=\inf_{\boldsymbol x\in\mathbb Z_+^n}Q(\boldsymbol x),
$$

possibly $-\infty$, which is the bottom of the [spectrum](../../../../Analysis/operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md) of the [closure](../../../../Analysis/operator-theory/symmetric-and-closed-unbounded-operators/closable-operator-and-closure.md) of $H_Q$.

## Depends on

- [Polynomial bosonic Hamiltonians and their ground-energy problems](polynomial-bosonic-hamiltonians.md)
- [Essentially self-adjoint operator and core](../../../../Analysis/operator-theory/symmetric-and-closed-unbounded-operators/essentially-self-adjoint-operator-and-core.md)
- [Scaled Cartesian Hermite products in three dimensions](../../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/cartesian-hermite-eigenbases/scaled-cartesian-hermite-products.md)
- [Schwartz functions and their seminorm topology](../../../../Analysis/distributions/tempered-distributions/definitions-and-examples/schwartz-space.md)
- [Closable operator and its closure](../../../../Analysis/operator-theory/symmetric-and-closed-unbounded-operators/closable-operator-and-closure.md)
- [Spectrum and eigenvalues of a closed operator](../../../../Analysis/operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)

## Proof depends on

- [Energy of a one-dimensional Hermite factor](../../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/cartesian-hermite-eigenbases/energy-of-each-hermite-factor.md)
- [Orthonormality of harmonic oscillator eigenstates](../../harmonic-oscillator-eigenstates/eigenstates-orthonormal-of-one-dim.md)
- [Finite span of the unit-width Hermite–Gaussian factors](../../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/cartesian-hermite-eigenbases/finite-span-of-hermite-gaussian-factors.md)
- [Density of polynomial multiples of a Gaussian in Euclidean space](../../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/cartesian-hermite-eigenbases/density-of-polynomial-gaussians-in-euclidean-space.md)
- [Parseval’s identity for a Hilbert basis](../../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md)
- [An orthonormal eigenbasis gives essential self-adjointness](../../../../Analysis/operator-theory/spectral-theory/partial-hilbert-operators/essential-self-adjointness-from-an-orthonormal-eigenbasis.md)

## Expansion

A good expansion adds a page for the symmetry, on the Schwartz space, of polynomials with real coefficients in commuting symmetric operators that preserve it.

## Sources

- U. Chabaud, M. Joseph, S. Mehraban and A. Motamedi, *Bosonic quantum computational complexity*, *Quantum* 10, 2110, 2026, doi:[10.22331/q-2026-05-20-2110](https://doi.org/10.22331/q-2026-05-20-2110) (not read; unverified); read in arXiv:2410.04274v3 ([arXiv](https://arxiv.org/abs/2410.04274v3)), whose numbering and pages are used: proof of Theorem 5.6, equation (211) and the sentences around it, pp. 79–80, stating, after Kieu, for $Q\in\mathbb Z_+[x_1,\dots,x_n]$, that the spectrum of $Q(N_1,\dots,N_n)$ is the set of values of $Q$ on $\mathbb Z_+^n$ (pp. 79–80). The eigenvalue identity for integer coefficients, the essential self-adjointness and the identity for the infimum over states are derived here.
- T. D. Kieu, *Quantum algorithm for Hilbert's tenth problem*, *International Journal of Theoretical Physics* 42, pp. 1461–1478, 2003, doi:[10.1023/A:1025780028846](https://doi.org/10.1023/A:1025780028846), cited by Chabaud et al. for the spectrum of $Q(N_1,\dots,N_n)$, p. 79 (not read; unverified).
