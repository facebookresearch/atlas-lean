# Symmetry of each orbital component on polynomial Gaussians

In units $\hbar=1$ let $\mathcal D$ be the space of functions on
$\mathbb R^3$ of the form $P(x)e^{-|x|^2/2}$ with $P$ a complex
polynomial. For any cyclic permutation $(a,b,c)$ of $(1,2,3)$ set

$$
L_a=-i\bigl(x_b\partial_{x_c}-x_c\partial_{x_b}\bigr)
$$

on these smooth representatives. Use the inner product
$\langle\phi,\psi\rangle=\int_{\mathbb R^3}\overline{\phi(x)}\psi(x)\,dx$.
Then for all $\phi,\psi\in\mathcal D$,

$$
\langle L_a\phi,\psi\rangle=\langle\phi,L_a\psi\rangle.
$$

This is symmetry on the indicated common domain, not an assertion
that the operator with this domain is self-adjoint.

## Depends on

- [Orbital weights on polynomial Gaussians](orbital-weights-on-polynomial-gaussians.md)

## Proof depends on

- [Orbital components preserve the degree bound](orbital-components-preserve-the-degree-bound.md)
- [Finite dimension of the Gaussian span](finite-dimension-of-the-gaussian-span.md)
- [Gaussian integral](../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)
- [Tonelli for products](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/products-of-measures-with-densities/lintegral-fintype-prod-eq-prod.md)
- [Pushforward of Haar measure by an invertible linear map](../../../Analysis/harmonic-analysis/modulation-spaces-and-uncertainty/linear-pushforward-of-haar-measure.md), for a rotation in the $bc$ plane.

## Expansion

Express rotation of a polynomial Gaussian as a finite sum with
differentiable scalar coefficients before differentiating its inner
product with a second rotated function.

## Sources

The symmetry identity is derived here from the orbital component
formula and invariance of Lebesgue measure under rotations.
