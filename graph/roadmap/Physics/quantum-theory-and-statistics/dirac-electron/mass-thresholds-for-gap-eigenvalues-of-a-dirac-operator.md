# Mass thresholds for gap eigenvalues of a Dirac operator

In units $\hbar=c=1$, let $m>0$ and let $D_0=-i\sum_{j=1}^3\alpha_j\partial_j+m\beta$ be the free Dirac operator on $L^2(\mathbb R^3;\mathbb C^4)$ with domain $H^1(\mathbb R^3;\mathbb C^4)$, where $\alpha_1,\alpha_2,\alpha_3,\beta$ are Hermitian $4\times4$ matrices, each squaring to $I_4$, any two distinct ones anticommuting. The free continuous spectrum consists of $(-\infty,-m]\cup[m,\infty)$.

Consider a bounded real Borel potential $V$ with $V(x)\to0$ as $|x|\to\infty$, acting on each of the four components by multiplication. For $D=D_0+VI_4$ with domain $H^1(\mathbb R^3;\mathbb C^4)$, which is self-adjoint since $V$ is bounded, all spectral points strictly between $-m$ and $m$ are isolated eigenvalues of finite multiplicity. If there are infinitely many distinct eigenvalues in this gap, their only possible accumulation points are $-m$ and $m$. The assertion does not require a gap eigenvalue to exist, or an infinite sequence to approach both thresholds.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): both Hamiltonians are considered as self-adjoint operators with their domains.
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): the domain is the order-one square-integrable Sobolev space, componentwise on the real and imaginary parts.
- [Scalar spectral densities on the two free Dirac energy shells](spectral-densities-on-the-free-dirac-energy-shells.md): the spectrum of $D_0$ is $(-\infty,-m]\cup[m,\infty)$.
- [Fourier multiplier on its maximal $L^2$ domain](../../../Analysis/operator-theory/integral-and-multiplication/free-laplacian/fourier-multiplier-on-its-maximal-domain.md): the free operator has a matrix symbol under the Fourier transform, applied componentwise; the maximal domain is where the transformed output is square integrable.

## Proof depends on

- [Energy spectrum of the free Dirac Hamiltonian](energy-spectrum-of-the-free-dirac-hamiltonian.md): the free symbol $h(\xi)$ has square $(|\xi|^2+m^2)I_4$ and branches $\pm\sqrt{|\xi|^2+m^2}$.
- [Compactness of products of multiplication and Fourier multipliers](../../../Analysis/operator-theory/integral-and-multiplication/free-laplacian/products-of-position-and-fourier-multipliers.md): at each real $E\in(-m,m)$ the entries of the symbol of $R_E=(D_0-EI)^{-1}$ are bounded and vanish at infinity, so the entries of both $VR_E$ and $R_EV$ are compact.
- [Compact operators as a closed star ideal](../../../Analysis/operator-theory/compact-and-fredholm/calkin/compact-endomorphism-closed-star-ideal.md): assembling the sixteen compact entries gives compact operators on the four-component Hilbert space.
- [Fredholm alternative, Riesz–Schauder form](../../../Analysis/operator-theory/compact-and-fredholm/riesz-schauder-theory/fredholm-alternative.md): apply the general compact-operator alternative to $I+VR_E$, not an alternative requiring $VR_E$ to be self-adjoint.
- [Open mapping theorem for Fréchet spaces](../../../Analysis/banach-spaces/duality-and-weak-topologies/f-spaces/open-mapping-frechet.md): a bijective bounded operator $I+VR_E$ on the Hilbert space has a bounded inverse.

## Sources

- Victor Ivrii, [*Partial Differential Equations*, APM346](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=395), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.4.2, Example 13.4.6, (13.4.7)–(13.4.8), p. 385, where Ivrii's $\gamma^j,\gamma^0$ in (13.4.7)–(13.4.8) play the role of the Hermitian matrices $\alpha_j,\beta$ here; Definition 13.4.5(c), p. 384, distinguishes discrete and essential spectrum. Ivrii describes the gap and its possible accumulation points without a proof. The bounded-potential case here makes the operator domain explicit.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=183), AMS Graduate Studies in Mathematics 157 (2014), §6.1, Theorem 6.4, p. 159; §6.4, Theorem 6.19, (6.35)–(6.36), pp. 171–172, and discussion of relative compactness, p. 173; §7.4, Lemma 7.21, (7.45), pp. 200–201. The Weyl theorem is an alternative proof route; the scalar multiplier lemma is used in the direct gap argument. Neither is a second source for the specific Dirac assertion.
