# Lower energy bound from repulsive electron interaction

Fix the nucleus at the origin, and let $x_1,x_2\in\mathbb R^3$ be the electron coordinates. Use the full spatial Hilbert space $L^2(\mathbb R^6;\mathbb C)$ and the operator domain $H^2(\mathbb R^6;\mathbb C)$. In the normalization with kinetic term $-\Delta$ per electron, write

$$H_\eta=-\Delta_{x_1}-\Delta_{x_2}-\frac{\gamma}{|x_1|}-\frac{\gamma}{|x_2|}+\frac{\eta}{|x_1-x_2|},\qquad \gamma>0,\quad\eta\ge0.$$

The operator satisfies $H_\eta\ge-\gamma^2I/2$: for each $\Psi$ in its domain,

$$\langle\Psi,H_\eta\Psi\rangle\ge-\frac{\gamma^2}{2}\|\Psi\|_2^2.$$

This is a lower bound for the whole two-electron Hamiltonian. It does not identify the bottom of its spectrum when $\eta>0$.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): take order two and exponent two, applied componentwise to real and imaginary parts.
- [Densely defined Hilbert operators and their adjoints](../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../Analysis/operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): a one-electron lower spectral edge bounds its quadratic expectation on every domain vector.
- [Product integral as an iterated integral](../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md): apply the one-electron bound in one coordinate at a time and integrate in the other. The remaining repulsion term is nonnegative. This gives twice the one-electron lower bound, not twice the essential-spectrum threshold as a cluster argument.
- [Spectrum of the three-dimensional hydrogen operator](../bound-states-of-the-radial-coulomb-equation/spectrum-of-the-three-dimensional-hydrogen-operator.md)

## Expansion

Attach the one-particle lower bound $-\Delta-\gamma/|x|\ge-\gamma^2 I/4$: (10.6), p. 258, excludes negative essential spectrum, and Theorem 10.10, (10.64), p. 268, gives the lowest eigenvalue. It bounds each one-electron contribution independently; a single product trial state would only give an upper bound on the infimum.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=293), 2nd ed., AMS Graduate Studies in Mathematics 157, §11.2, (11.21) and the positivity argument immediately preceding it, p. 281; (11.6)–(11.8), p. 277, the one-electron essential spectrum in (10.6), p. 258, and the lowest eigenvalue in Theorem 10.10, p. 268.
