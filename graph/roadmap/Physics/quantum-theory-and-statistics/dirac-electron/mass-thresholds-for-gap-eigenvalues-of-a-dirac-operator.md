# Mass thresholds for gap eigenvalues of a Dirac operator

In units $\hbar=c=1$, let $m>0$ and let $D_0=-i\sum_{j=1}^3\alpha_j\partial_j+m\beta$ be the free Dirac operator on $L^2(\mathbb R^3;\mathbb C^4)$ with domain $H^1(\mathbb R^3;\mathbb C^4)$. The four Hamiltonian matrices are Hermitian, square to the identity and anticommute in distinct directions. The free continuous spectrum consists of $(-\infty,-m]\cup[m,\infty)$.

Consider a bounded real Borel potential $V$ with $V(x)\to0$ as $|x|\to\infty$, acting on each of the four components by multiplication. For $D=D_0+VI_4$, all spectral points strictly between $-m$ and $m$ are isolated eigenvalues of finite multiplicity. If there are infinitely many distinct eigenvalues in this gap, their only possible accumulation points are $-m$ and $m$. The assertion does not require a gap eigenvalue to exist, or an infinite sequence to approach both thresholds.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): both Hamiltonians are considered as self-adjoint operators with their domains.
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): the domain is the order-one square-integrable Sobolev space, componentwise on the real and imaginary parts.
- [Fourier multiplier on its maximal $L^2$ domain](../../../Analysis/operator-theory/integral-and-multiplication/free-laplacian/fourier-multiplier-on-its-maximal-domain.md): the free operator has a matrix symbol under the Fourier transform, applied componentwise; the maximal domain is where the transformed output is square integrable.

## Proof depends on

- [Energy spectrum of the free Dirac Hamiltonian](energy-spectrum-of-the-free-dirac-hamiltonian.md): the free symbol $h(\xi)$ has square $(|\xi|^2+m^2)I_4$ and branches $\pm\sqrt{|\xi|^2+m^2}$. Each energy level is a Lebesgue-null sphere, point, or empty set, so the free operator has no eigenvalues.
- [Compactness of products of multiplication and Fourier multipliers](../../../Analysis/operator-theory/integral-and-multiplication/free-laplacian/products-of-position-and-fourier-multipliers.md): the entries of $(h(\xi)-iI_4)^{-1}=(h(\xi)+iI_4)/(|\xi|^2+m^2+1)$ are bounded and vanish at infinity. Each entry of $V(D_0-iI)^{-1}$ is therefore compact.
- [Compact operators as a closed star ideal](../../../Analysis/not-yet-classified/calkin/compact-endomorphism-closed-star-ideal.md): the compact entries assemble into a compact operator on the finite component sum, and the second resolvent identity gives the compact difference $-(D-iI)^{-1}V(D_0-iI)^{-1}$.

## Expansion

Attach Weyl’s theorem for self-adjoint operators with compact resolvent difference at one common resolvent point (Teschl, §6.4, Theorem 6.19, pp. 171–172); the free operator here is unbounded in both directions.

## Sources

- Victor Ivrii, [*Partial Differential Equations*, APM346](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=395), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.4.2, Example 13.4.6, (13.4.7)–(13.4.8), p. 385; Definition 13.4.5(c), p. 384, distinguishes discrete and essential spectrum. Ivrii describes the gap and its possible accumulation points without a proof. The bounded-potential case here makes the operator domain explicit.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=183), AMS Graduate Studies in Mathematics 157 (2014), §6.1, Theorem 6.4, p. 159; §6.4, Theorem 6.19, (6.35)–(6.36), pp. 171–172, and discussion of relative compactness, p. 173; §7.4, Lemma 7.21, (7.45), pp. 200–201. These are abstract perturbation and scalar multiplier inputs, not a second source for the specific Dirac example.
