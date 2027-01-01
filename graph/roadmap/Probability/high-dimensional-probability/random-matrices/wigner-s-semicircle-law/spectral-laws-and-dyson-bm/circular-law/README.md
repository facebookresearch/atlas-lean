# The circular law for i.i.d. random matrices

Take an infinite array of independent, identically distributed complex random variables with mean zero and second absolute moment one. For each $n$, scale its upper-left $n\times n$ block by $n^{-1/2}$ and put mass $1/n$ at each eigenvalue, counted with algebraic multiplicity. Almost surely these measures converge weakly to the uniform probability measure on the unit disk.

## Idea

Eigenvalues of a non-Hermitian matrix are hard to control directly. Girko's identity rewrites their logarithmic potential using singular values of shifted matrices. The limiting singular-value laws are universal, but weak convergence alone does not control the logarithm near zero. Bounds on both the least singular value and the number of small ones supply that control. The replacement principle then reduces the limit to the complex Gaussian case, where the eigenvalue law is explicit.

## Statements

- [Circular law for non-Hermitian i.i.d. random matrices](circular-law-for-iid-matrices.md)
- [Replacement by comparison of logarithmic potentials](logarithmic-potential-replacement-principle.md)
- [Universality of shifted singular-value measures](shifted-singular-value-universality.md)
- [Polynomial lower-tail bound for the least singular value](least-singular-value-polynomial-lower-tail.md)
- [Lower bound for intermediate shifted singular values](intermediate-shifted-singular-value-bound.md)
- [Uniform logarithmic integrability for shifted singular-value measures](shifted-singular-log-uniform-integrability.md)

## Related results

- [Circular law for the complex Ginibre ensemble](../complex-ginibre-circular-law.md): the Gaussian special case, used to identify the limit after replacement.
