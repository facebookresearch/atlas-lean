# Existence and uniqueness of the Cholesky factorization

Let $n \ge 0$ be an integer and let $A$ be a real $n \times n$ matrix. If $A$ is positive definite, that is, symmetric with $x^{\mathsf T} A x > 0$ for every nonzero $x \in \mathbb{R}^n$, then there is exactly one real upper triangular $n \times n$ matrix $R$ (so $R_{ij} = 0$ whenever $j < i$) whose diagonal entries are all positive and such that

$$A = R^{\mathsf T} R .$$

Conversely, for every real upper triangular $n \times n$ matrix $T$ whose diagonal entries are all nonzero, the matrix $T^{\mathsf T} T$ is positive definite. The case $n = 0$, the empty matrix, is included.

## Informally uses

- [Schur complement of a positive-definite block matrix is positive definite](../../positive-definite-matrices/positive-definiteness-of-schur-complements/schur-complement-pos-def.md)

## Related topics

- [Sylvester's criterion](../../positive-definite-matrices/sylvester-s-criterion/pos-def-iff-leading-principal-minors-pos.md)
- [LU decomposition without pivoting](../lu-decomposition/exists-lu-decomposition-of-minors-ne-zer.md)
- The $LDL^{\mathsf H}$ decomposition of a positive definite matrix: [`LDL.lower_conj_diag`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Matrix/LDL.lean#L116 "LDL.lower_conj_diag").
- [No element growth in Cholesky factorization](../../../ComputerScience/algebraic-and-numerical-algorithms/floating-point-arithmetic-and-rounding/rounding-error-analysis/sum-abs-mul-abs-le-sqrt-mul-sqrt.md): why the factorization is stable without pivoting.
- [Conjugate gradient method](../iterative-methods-for-linear-systems/conjugate-gradient-method/README.md): the iterative alternative for large sparse positive definite systems, often preconditioned by an incomplete Cholesky factor.

## Sources

- S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, 7.62, p. 266 (positive definiteness), and 7.63, p. 267 (existence and uniqueness of the upper triangular Cholesky factor with positive diagonal over $\mathbb R$ or $\mathbb C$). The empty-matrix case is derived here. <https://linear.axler.net/LADR4e.pdf#page=280>
- R. van de Geijn and M. Myers, *Advanced Linear Algebra: Foundations to Frontiers*, The University of Texas at Austin, online edition, Subsection 5.4.2, Theorem 5.4.2.1 (Cholesky factorization theorem: a Hermitian positive definite $A$ has a lower triangular $L$ with $A = LL^H$, unique when the diagonal elements of $L$ are restricted to be positive), proved in Subsection 5.4.4. <https://www.cs.utexas.edu/~flame/laff/alaff/chapter05-cholesky-factorization-theorem.html>
- L. Vandenberghe, *Cholesky factorization*, UCLA ECE133A, Fall 2025, lecture 12, slide 12.9 (a real Gram matrix is positive definite exactly when its columns of origin are linearly independent), slide 12.14 (existence of the real upper triangular factor with positive diagonal), and slides 12.5, 12.15–12.16 (Schur complement and recursive proof). <https://www.seas.ucla.edu/~vandenbe/133A/lectures/chol.pdf>
- Y. Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003, Section 10.8.3, Incomplete Gram–Schmidt and ILQ, which uses the uniqueness of the Cholesky factorization with a triangular factor having positive diagonal elements. <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>
