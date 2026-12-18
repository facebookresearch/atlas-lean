# Cholesky factorization

Every real symmetric positive definite matrix factors uniquely as $A = R^{\mathsf T} R$ with $R$ upper triangular with positive diagonal. The factorization is Gaussian elimination specialized to symmetric positive definite matrices: it needs no pivoting, is backward stable, costs about $n^3/3$ flops, and is the standard direct solver for such systems, for least squares through the normal equations, and as the source of (incomplete) factorizations used as preconditioners.

- [Existence and uniqueness of the Cholesky factorization](existence-and-uniqueness-of-the-cholesky-factorization.md)

## Related topics

- [LU decomposition](../lu-decomposition/README.md)
- [Sylvester's criterion](../../positive-definite-matrices/sylvester-s-criterion/README.md)
- [Rounding error analysis](../../../ComputerScience/algebraic-and-numerical-algorithms/numerical-and-floating-point-algorithms/rounding-error-analysis/README.md)
- [Exact rational linear algebra](../../../ComputerScience/algebraic-and-numerical-algorithms/numerical-and-floating-point-algorithms/exact-rational-linear-algebra/README.md): the $LDL^{\mathsf T}$ certificate of positive definiteness.
