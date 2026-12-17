# Orbital weights on polynomial Gaussians

In units $\hbar=1$, consider complex wave functions on $\mathbb R^3$ of the form $P(x)e^{-|x|^2/2}$, with $P$ a complex polynomial; denote their space by $\mathcal D$. Its norm is $\|\psi\|_2=(\int_{\mathbb R^3}|\psi(x)|^2\,dx)^{1/2}$. Write $p_j=-i\partial_{x_j}$, $L=x\times p$, $L^2=L_1^2+L_2^2+L_3^2$, and $L_\pm=L_1\pm iL_2$. For example, $L_3=-i(x_1\partial_{x_2}-x_2\partial_{x_1})$; the other two components are obtained by cycling the indices.

For $\ell\ge0$ and $m\in\mathbb Z$, the joint weight space $\mathcal H_{\ell,m}$ here consists of the $\psi\in\mathcal D$ with $L^2\psi=\ell(\ell+1)\psi$ and $L_3\psi=m\psi$. Operators are applied to the displayed smooth representatives, not to arbitrary $L^2$ functions.

## Depends on

- [Schwartz3](../../../Analysis/harmonic-analysis/fourier-transform/restriction-and-smoothing/bochner-riesz-critical-exponent3-d/schwartz3.md)
- [Contracted Gaussian basis function](../../../Chemistry/quantum-chemistry-and-spectroscopy/gaussian-basis-sets/contracted-gaussian-basis-function.md): the Cartesian primitives at the origin with exponent $1/2$ are the monomials times the Gaussian; take their finite complex span here.
- [Partial derivative along a coordinate axis](../../../Analysis/real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md): apply the real coordinate derivative to the real and imaginary parts of a wave function.
- [Eigenspace of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): take $p=2$, complex values, and Lebesgue measure on $\mathbb R^3$ for the ambient norm. The orbital operators here act on the indicated smooth representatives.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=223), AMS Graduate Studies in Mathematics 157, §8.1, p. 208, momentum convention before (8.5); §8.2, pp. 210–211, (8.16)–(8.18), (8.22)–(8.26).
- [Orbital components as position–momentum differences](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/AngularMomentum.lean#L76 "QuantumMechanics.angularMomentumCLM"): The pinned Physlib definition on Schwartz functions retains the physical momentum units.
- [Raising and lowering combinations](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/AngularMomentum/DimThree.lean#L239 "QuantumMechanics.angularMomentumRaisingCLM"): The lowering combination is defined in the same file at line 242.
