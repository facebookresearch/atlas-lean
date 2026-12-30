# Orbital components preserve the degree bound

Let $k\ge 0$ be an integer and let $(a,b,c)$ be any cyclic permutation of $(1,2,3)$. In units $\hbar=1$, the orbital component $L_a$ preserves the space $\mathcal D_k$ of polynomial Gaussians on $\mathbb R^3$ whose polynomial factor has total degree at most $k$. With $i$ the imaginary unit, for every $\psi\in\mathcal D_k$ we have

$$
L_a\psi=-i\bigl(x_b\partial_{x_c}\psi-x_c\partial_{x_b}\psi\bigr)\in\mathcal D_k.
$$

## Depends on

- [Orbital weights on polynomial Gaussians](orbital-weights-on-polynomial-gaussians.md)
- [Polynomial Gaussians of bounded total degree](polynomial-gaussians-of-bounded-total-degree.md)
- [Invariant subspace of a linear operator](../../../LinearAlgebra/linear-maps-and-duality/invariant-subspace.md)

## Proof depends on

- [Product rule for partial derivatives](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): for the real and imaginary parts of the polynomial times the real Gaussian $G(x)=e^{-|x|^2/2}$.
- [Derivative of the Gaussian](../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-gaussian.md): the one-variable rule for the factor $e^{-x_j^2/2}$ in coordinate $j$. The full coordinate derivative of $G$ is cited below.
- [The cross product of a vector with itself is zero](../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/cross-self.md): use $x\times x=0$ for the cancellation of the two terms differentiating $G$ in the antisymmetric expression for $L_a$.
- [Derivative of a polynomial function via formal partial derivatives](../../../Analysis/approximation-theory/polynomial-approximation-with-derivatives-in-sev/has-fderiv-at-mv-polynomial-eval.md): for the terms differentiating the polynomial.
- [Degree drop for a nonzero polynomial partial derivative](../../../Algebra/not-yet-classified/pderiv-aeval/total-degree-pderiv-lt.md): apply before multiplication by the remaining coordinate.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=222), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §8.1, p. 208, (8.4) and the momentum convention following it; §8.2, p. 210, (8.17)–(8.18) and the assertion after (8.23). The book states invariance without working out the product-rule cancellation.
- Physlib v4.36.0, [`QuantumMechanics.HarmonicOscillator.deriv_realGaussian`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/QuantumMechanics/HarmonicOscillator/Vacuum.lean#L70-L82): $\partial_{x_j}G(x)=-x_jG(x)$, here in dimension three. This is the coordinate derivative only, checked with `#print axioms`.
- Mathlib v4.36.0, [`MvPolynomial.totalDegree_X`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Degrees.lean#L468-L470) and [`MvPolynomial.totalDegree_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Degrees.lean#L502-L504): the degree of a coordinate and the product degree bound, checked with `#print axioms`.
