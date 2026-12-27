# Embedded product eigenvalues without electron repulsion

Fix the nucleus at the origin, take $\gamma>0$ and use the [fixed-nucleus Coulomb Hamiltonians](fixed-nucleus-coulomb-hamiltonian.md) with kinetic term $-\Delta$ per electron. Write $h_\gamma$ for the one-electron operator. Set the repulsive coupling $\eta$ to zero in the two-electron operator $H_\eta$. Here $H_0$ retains both nuclear attractions. Use its self-adjoint realization on the full spatial Hilbert space $L^2(\mathbb R^6;\mathbb C)$ with domain $H^2(\mathbb R^6;\mathbb C)$.

For every pair of positive integers $n,m$, the point spectrum of $H_0$ contains

$$
-\frac{\gamma^2}{4}\left(\frac{1}{n^2}+\frac{1}{m^2}\right).
$$

The one-electron operator $h_\gamma$ has bound states at energies $-\gamma^2/(4n^2)$ and $-\gamma^2/(4m^2)$. For eigenfunctions $u,v$ at these respective energies, the product $\Psi(x_1,x_2)=u(x_1)v(x_2)$, with $x_1,x_2\in\mathbb R^3$, is an eigenfunction of $H_0$ at the displayed energy.

Some of these product eigenvalues belong to the essential spectrum of $H_0$, meaning the spectrum with isolated eigenvalues of finite multiplicity removed.

## Depends on

- [Fixed-nucleus Coulomb Hamiltonian for one or two electrons](fixed-nucleus-coulomb-hamiltonian.md)
- [Spectrum and eigenvalues of a closed operator](../../../Analysis/operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Essential spectrum of a possibly unbounded self-adjoint operator](../../../Analysis/operator-theory/compact-and-fredholm/compact-operators/essential-spectrum-as-the-intersection-of-compactly-perturbed-spectra.md): the convention for the essential spectrum.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): take order two and exponent two, applied componentwise to real and imaginary parts.
- [Densely defined Hilbert operators and their adjoints](../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Proof depends on

- [One-electron Coulomb eigenfunctions in three dimensions](one-electron-coulomb-eigenfunctions.md): the two one-electron states in $H^2(\mathbb R^3;\mathbb C)$.
- [Coordinate derivatives of tensor products of distributions](coordinate-derivatives-of-tensor-products.md): differentiation in either electron coordinate, including repeated and mixed partials through order two.
- [Hilbert tensor identification for product measure spaces](../../../Analysis/hilbert-spaces/separable-hilbert-spaces/product-and-sum-models-for-hilbert-tensors/hilbert-tensor-identification-for-product-measure-spaces.md): square integrability of the products of weak derivatives and the norm of $\Psi$.
- [Inclusion of $L^2$ in $L^1$ for finite measures](../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/mono-exponent.md): local integrability on bounded sets.
- [Weak derivative](../../../Analysis/function-spaces/sobolev-embedding-theorem/is-weak-deriv.md): the test-function definition in each real component.
- [Sobolev space $W^{k,p}(\mathbb R^n)$](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): the $H^2(\mathbb R^6;\mathbb C)$ domain criterion, including the mixed derivatives.
- [Fourier realization of the negative Laplacian](../../../Analysis/operator-theory/integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md): the sum of the pure second weak partials with a minus sign.
- [Fixed-nucleus Coulomb Hamiltonian for one or two electrons](fixed-nucleus-coulomb-hamiltonian.md): the two coordinatewise multiplication terms at $\eta=0$.
- [Kato's bound for potentials lifted from at most three coordinates](kato-bound-for-lifted-potentials.md): domains of the nuclear multipliers and self-adjointness of $H_0$.
- [Essential spectrum threshold for a helium-like atom](essential-spectrum-threshold-for-a-helium-like-atom.md): the case $\eta=0$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=293), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), author's online edition. §11.2, (11.19)–(11.20) and the adjoining text, p. 281, treats products of one-particle eigenfunctions at zero repulsion and the embedded eigenvalues. See §11.1, (11.6)–(11.8) and Theorem 11.1, p. 277, for the atomic operator; §10.2, (10.5), p. 258, and §10.4, Theorem 10.10, (10.64)–(10.65), p. 268, for the one-electron states; §6.4, before (6.29), p. 170, for the essential spectrum.
- Teschl, same edition, [§7.2, (7.21)–(7.23) and the paragraph following (7.23), p. 195](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=207), for the weak-derivative criterion; §7.3, (7.28)–(7.32), pp. 197–198, for the kinetic operator. §1.4, (1.42)–(1.43), p. 53, identifies the product space; §4.6, (4.50)–(4.52), p. 143, defines the abstract tensor action.
- Semyon Dyatlov, [*Lecture notes for 18.155: distributions, elliptic regularity, and applications to PDEs*](https://math.mit.edu/~dyatlov/18.155/155-notes.pdf#page=79), MIT, December 1, 2026, §7.1, (7.1)–(7.3), p. 77, and Proposition 7.3(3), p. 79, for products of functions in separate variables and the two distributional differentiation rules; §3.1.1, (3.2) and the multi-index convention, pp. 38–39.

## Related topics

- [Tensor polynomial on the common power domain](../../../Analysis/operator-theory/spectral-theory/spectrum-of-self-adjoint-operators/polynomials-in-self-adjoint-tensor-factors/tensor-polynomial-on-the-common-power-domain.md)
- [Three-dimensional Bohr levels are the hydrogen-like levels with Z = 1](../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/energy-level-eq-hydrogen-energy.md)
