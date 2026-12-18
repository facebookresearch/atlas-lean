# Embedded product eigenvalues without electron repulsion

Fix the nucleus at the origin, and let $x_1,x_2\in\mathbb R^3$ be the electron coordinates. Use the self-adjoint realization on the full spatial Hilbert space $L^2(\mathbb R^6;\mathbb C)$ and the operator domain $H^2(\mathbb R^6;\mathbb C)$. In the normalization with kinetic term $-\Delta$ per electron, write

$$H_\eta=-\Delta_{x_1}-\Delta_{x_2}-\frac{\gamma}{|x_1|}-\frac{\gamma}{|x_2|}+\frac{\eta}{|x_1-x_2|},\qquad \gamma>0,\quad\eta\ge0.$$

Set $\eta=0$. For positive integers $n,m$, the point spectrum contains

$$-\frac{\gamma^2}{4}\left(\frac1{n^2}+\frac1{m^2}\right).$$

Products of one-electron bound states with these principal indices give the eigenfunctions. In particular, some of these eigenvalues lie in the essential spectrum of $H_0$. Here $H_0$ denotes the two-electron operator **without repulsion**, not the free Laplacian.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../../Analysis/operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): take order two and exponent two, applied componentwise to real and imaginary parts.
- [Densely defined Hilbert operators and their adjoints](../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Proof depends on

- [Essential spectrum threshold for a helium-like atom](essential-spectrum-threshold-for-a-helium-like-atom.md): for example $n=m=2$ gives $-\gamma^2/8$, strictly above the essential-spectrum threshold $-\gamma^2/4$.
- [Product integral as an iterated integral](../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md): the norm of a product of normalized one-electron eigenfunctions on the two independent coordinates is one. The derivatives of total order at most two factor in the same way, so the product belongs to the stated domain. Acting in each coordinate adds the two eigenvalues.
- [Three-dimensional Bohr levels are the hydrogen-like levels with Z = 1](../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/energy-level-eq-hydrogen-energy.md): here the Coulomb coupling $k=\gamma$ includes the nuclear charge. Setting $\hbar^2/(2m_{\rm e})=1$ gives $\mathrm{Ry}=m_{\rm e}\gamma^2/(2\hbar^2)=\gamma^2/4$; the positive principal index is one more than the zero-based index of (10.64). This identifies the energy, not an eigenvector in the operator domain.
- [Spectrum of the three-dimensional hydrogen operator](../bound-states-of-the-radial-coulomb-equation/spectrum-of-the-three-dimensional-hydrogen-operator.md)

## Expansion

Attach the one-electron Coulomb eigenfunctions and levels of Theorem 10.10, (10.64)–(10.65), p. 268. The energy-level formula alone is not an existence theorem for the required eigenvectors. Self-adjointness on the stated domain uses Theorem 11.1, (11.8), p. 277.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=293), 2nd ed., AMS Graduate Studies in Mathematics 157, §11.2, helium-like example (11.19)–(11.20), p. 281; one-electron eigenvalues in Theorem 10.10, (10.64), p. 268, and action on tensor products (4.50)–(4.52), p. 143.
