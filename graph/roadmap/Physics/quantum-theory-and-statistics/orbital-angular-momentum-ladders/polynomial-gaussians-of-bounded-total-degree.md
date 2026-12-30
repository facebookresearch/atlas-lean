# Polynomial Gaussians of bounded total degree

For $x=(x_1,x_2,x_3)\in\mathbb R^3$, write $G(x)=e^{-|x|^2/2}$, with $|x|$ the Euclidean norm. For each integer $k\ge 0$, define the subspace $\mathcal D_k$ of the complex polynomial Gaussians $\mathcal D$ by

$$
\mathcal D_k=\operatorname{span}_{\mathbb C}
\{x\mapsto x^\alpha G(x):\alpha\in\{0,1,2,\ldots\}^3,\ |\alpha|\le k\}.
$$

Here $x^\alpha=x_1^{\alpha_1}x_2^{\alpha_2}x_3^{\alpha_3}$. The cutoff is on the total degree $|\alpha|=\alpha_1+\alpha_2+\alpha_3$ of each monomial in the polynomial factor.

## Depends on

- [Orbital weights on polynomial Gaussians](orbital-weights-on-polynomial-gaussians.md): the ambient domain $\mathcal D$.
- [Real Euclidean space](../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Multi-index monomial](../../../Analysis/harmonic-analysis/integral-transforms/hausdorff-moment-problem/monomial-2.md)
- [Multivariate polynomials](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Span of a set of vectors](../../../LinearAlgebra/bases-and-dimension/span.md)

## Proof depends on

None.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=222), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §8.2, p. 210, (8.22)–(8.23), in three dimensions.
