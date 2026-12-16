# Existence and uniqueness of the Cholesky factorization

Let $A$ be a real symmetric positive definite $n \times n$ matrix. Then there is exactly one real upper triangular $n \times n$ matrix $R$ with positive diagonal entries such that

$$A = R^{\mathsf T} R .$$

Conversely, if $R$ is real, upper triangular and has nonzero diagonal entries, then $R^{\mathsf T} R$ is symmetric positive definite, since $x^{\mathsf T} R^{\mathsf T} R x = \|Rx\|_2^2 > 0$ for $x \ne 0$; so the factorization characterizes symmetric positive definite matrices and gives a practical test for positive definiteness. Computing $R$ costs about $n^3/3$ flops, half the cost of an LU factorization, and needs no pivoting.

Proof, by induction on $n$, following the algorithm that computes $R$ one row at a time. Partition

$$A = \begin{pmatrix} a_{11} & a^{\mathsf T} \\ a & A_{22} \end{pmatrix}, \qquad R = \begin{pmatrix} r_{11} & r^{\mathsf T} \\ 0 & R_{22} \end{pmatrix}.$$

Then $A = R^{\mathsf T} R$ is equivalent to $r_{11}^2 = a_{11}$, $r_{11} r = a$ and $R_{22}^{\mathsf T} R_{22} = A_{22} - r r^{\mathsf T} = A_{22} - a a^{\mathsf T}/a_{11}$. Positive definiteness gives $a_{11} = e_1^{\mathsf T} A e_1 > 0$, so $r_{11} > 0$ forces $r_{11} = \sqrt{a_{11}}$ and $r = a/r_{11}$. The Schur complement $A_{22} - a a^{\mathsf T}/a_{11}$ is symmetric positive definite (apply the Schur complement result to $A$ with its first row and column moved last), and by the induction hypothesis it has exactly one factor $R_{22}$ of the required form. Hence $R$ exists and every step of its construction was forced.

## Proof depends on

- [Schur complement of a positive-definite block matrix is positive definite](../../../positive-definite-matrices/positive-definiteness-of-schur-complements/schur-complement-pos-def.md)

## Related topics

- [Sylvester's criterion](../../../positive-definite-matrices/sylvester-s-criterion/pos-def-iff-leading-principal-minors-pos.md): positive leading principal minors, which make $A = LU$ without pivoting and, by symmetry, $A = LDL^{\mathsf T}$ with $D > 0$, so $R = D^{1/2} L^{\mathsf T}$.
- [LU decomposition without pivoting](../lu-decomposition/exists-lu-decomposition-of-minors-ne-zer.md)
- The $LDL^{\mathsf H}$ decomposition of a positive definite matrix, with $L$ lower triangular and $D$ diagonal, is [`LDL.lower_conj_diag`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Matrix/LDL.lean#L116 "LDL.lower_conj_diag") in Mathlib, for real and complex positive definite matrices; the existence of $R$ follows from it by scaling with $D^{1/2}$, while uniqueness does not.
- [No element growth in Cholesky factorization](../../../../ComputerScience/algebraic-and-numerical-algorithms/rounding-error-analysis/sum-abs-mul-abs-le-sqrt-mul-sqrt.md): why the factorization is stable without pivoting.
- [Conjugate gradient method](../../iterative-methods-for-linear-systems/conjugate-gradient-method/README.md): the iterative alternative for large sparse positive definite systems, often preconditioned by an incomplete Cholesky factor.

## Sources

- R. van de Geijn and M. Myers, *Advanced Linear Algebra: Foundations to Frontiers*, The University of Texas at Austin, online edition, Subsection 5.4.2, Theorem 5.4.2.1 (Cholesky factorization theorem: a Hermitian positive definite $A$ has a lower triangular $L$ with $A = LL^H$, unique when the diagonal elements of $L$ are restricted to be positive), proved in Subsection 5.4.4. <https://www.cs.utexas.edu/~flame/laff/alaff/chapter05-cholesky-factorization-theorem.html>
- T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*, online edition, Section 2.9, Exploiting matrix structure: Definition 2.9.3 (SPD matrix), Theorem 2.9.3 (Cholesky factorization $\mathbf{A} = \mathbf{R}^T\mathbf{R}$ with $\mathbf{R}$ upper triangular with positive diagonal elements), the remark that pivoting is necessary neither for existence nor for stability, and the operation count $\sim \frac13 n^3$ flops. <https://fncbook.com/structure>
- L. Vandenberghe, ECE133A lecture slides, UCLA, Fall 2025, lecture 12, Cholesky factorization: the factorization theorem and its complexity $\frac13 n^3$ (slide 12.14), the recursive algorithm (slide 12.15) and the discussion of why it works for every positive definite matrix (slide 12.16), with the Schur complement property cited there (slide 12.5). <https://www.seas.ucla.edu/~vandenbe/133A/lectures/chol.pdf>
- Y. Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003, Section 10.8.3, Incomplete Gram–Schmidt and ILQ, which uses the uniqueness of the Cholesky factorization with a triangular factor having positive diagonal elements. <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>
