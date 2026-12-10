# Existence and uniqueness of the Cholesky factorization

Let $n \ge 0$ be an integer and let $A$ be a real $n \times n$ matrix. If $A$ is positive definite, that is, symmetric with $x^{\mathsf T} A x > 0$ for every nonzero $x \in \mathbb{R}^n$, then there is exactly one real upper triangular $n \times n$ matrix $R$ (so $R_{ij} = 0$ whenever $j < i$) whose diagonal entries are all positive and such that

$$A = R^{\mathsf T} R .$$

Conversely, for every real upper triangular $n \times n$ matrix $T$ whose diagonal entries are all nonzero, the matrix $T^{\mathsf T} T$ is positive definite. For $n = 0$ both statements concern the empty matrix and hold trivially.

## Informally uses

- [Schur complement of a positive-definite block matrix is positive definite](../../positive-definite-matrices/positive-definiteness-of-schur-complements/schur-complement-pos-def.md)

## Related topics

- [Sylvester's criterion](../../positive-definite-matrices/sylvester-s-criterion/pos-def-iff-leading-principal-minors-pos.md): positive leading principal minors, which make $A = LU$ without pivoting and, by symmetry, $A = LDL^{\mathsf T}$ with $D > 0$, so $R = D^{1/2} L^{\mathsf T}$.
- [LU decomposition without pivoting](../lu-decomposition/exists-lu-decomposition-of-minors-ne-zer.md)
- The $LDL^{\mathsf H}$ decomposition of a positive definite matrix, with $L$ lower triangular and $D$ diagonal, is [`LDL.lower_conj_diag`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Matrix/LDL.lean#L116 "LDL.lower_conj_diag") in Mathlib, for real and complex positive definite matrices; the existence of $R$ follows from it by scaling with $D^{1/2}$, while uniqueness does not.
- [No element growth in Cholesky factorization](../../../ComputerScience/algebraic-and-numerical-algorithms/rounding-error-analysis/sum-abs-mul-abs-le-sqrt-mul-sqrt.md): why the factorization is stable without pivoting.
- [Conjugate gradient method](../conjugate-gradient-method/README.md): the iterative alternative for large sparse positive definite systems, often preconditioned by an incomplete Cholesky factor.

## Sources

- S. Axler, *Linear Algebra Done Right*, 4th edition, Springer, 2024 (open access, https://linear.axler.net/LADR4e.pdf), 7.62 (positive definite matrix) and 7.63 (Cholesky factorization: existence and uniqueness of an upper triangular $R$ with positive diagonal and $B = R^* R$ for a positive definite $B$ over $\mathbb{R}$ or $\mathbb{C}$), p. 267.
- R. van de Geijn and M. Myers, *Advanced Linear Algebra: Foundations to Frontiers*, The University of Texas at Austin, online edition, Subsection 5.4.2, Theorem 5.4.2.1 (Cholesky factorization theorem: a Hermitian positive definite $A$ has a lower triangular $L$ with $A = LL^H$, unique when the diagonal elements of $L$ are restricted to be positive), proved in Subsection 5.4.4. <https://www.cs.utexas.edu/~flame/laff/alaff/chapter05-cholesky-factorization-theorem.html>
- T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*, online edition, Section 2.9, Exploiting matrix structure: Definition 2.9.3 (SPD matrix), Theorem 2.9.3 (Cholesky factorization $\mathbf{A} = \mathbf{R}^T\mathbf{R}$ with $\mathbf{R}$ upper triangular with positive diagonal elements), the remark that pivoting is necessary neither for existence nor for stability, and the operation count $\sim \frac13 n^3$ flops. <https://fncbook.com/structure>
- L. Vandenberghe, ECE133A lecture slides, UCLA, Fall 2025, lecture 12, Cholesky factorization: the factorization theorem and its complexity $\frac13 n^3$ (slide 12.14), the recursive algorithm (slide 12.15) and the discussion of why it works for every positive definite matrix (slide 12.16), with the Schur complement property cited there (slide 12.5). <https://www.seas.ucla.edu/~vandenbe/133A/lectures/chol.pdf>
- Y. Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003, Section 10.8.3, Incomplete Gram–Schmidt and ILQ, which uses the uniqueness of the Cholesky factorization with a triangular factor having positive diagonal elements. <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>
