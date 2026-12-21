# Condition number of the normal equations

For a real $m \times n$ matrix $A$ with $m \ge n \ge 1$, let $\sigma_1 \ge \dots \ge \sigma_n \ge 0$ be its [singular values](../singular-values-svd-and-polar-decomposition/singular-values/singular-values.md), the square roots of the eigenvalues of $A^{\mathsf T} A$, and define the $2$-norm condition number of $A$ by $\kappa(A) = \sigma_1/\sigma_n$ when $\sigma_n > 0$, that is, when the columns of $A$ are linearly independent, and $\kappa(A) = \infty$ otherwise; for full column rank this is $\|A\|_2 \|A^+\|_2$ with the pseudoinverse $A^+ = (A^{\mathsf T}A)^{-1}A^{\mathsf T}$, and for $m = n$ it is the [condition number of a square matrix](../condition-numbers-of-sign-matrices/condition-number.md). If $m > n$, then the $n \times n$ matrix $A^{\mathsf T} A$ of the normal equations $A^{\mathsf T} A x = A^{\mathsf T} b$ satisfies

$$\kappa(A^{\mathsf T} A) = \kappa(A)^2 ,$$

with the convention $\infty^2 = \infty$. So solving a least-squares problem through the normal equations can lose about twice as many digits as the conditioning of the problem through $A$ alone warrants, which is why orthogonal factorizations (QR or the SVD) are preferred for ill-conditioned problems.

Proof: by the [singular value decomposition](../singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/real-singular-value-decomposition.md) $A = U\Sigma V^{\mathsf T}$, so $A^{\mathsf T}A = V (\Sigma^{\mathsf T}\Sigma) V^{\mathsf T}$ is symmetric positive semidefinite with eigenvalues, and hence singular values, $\sigma_1^2 \ge \dots \ge \sigma_n^2$. Its condition number, as an $n \times n$ matrix, is $\sigma_1^2/\sigma_n^2$ when $\sigma_n > 0$, and $\infty$ when $\sigma_n = 0$.

The same proof applies verbatim when $m = n$: then $\kappa(A)$ is the condition number of the square matrix $A$, and $\kappa(A^{\mathsf T}A) = \kappa(A)^2$ again. For a square nonsingular $A$ this is Saad's (8.8); for a singular one both sides are $\infty$ under the convention above. The Driscoll–Braun theorem cited below states only $m > n$, where the normal equations are used.

## Depends on

- [Singular values of a linear map](../singular-values-svd-and-polar-decomposition/singular-values/singular-values.md)
- [Condition number of a square real matrix](../condition-numbers-of-sign-matrices/condition-number.md)
- [Pseudoinverse of a linear map](../generalized-inverses-and-least-squares/pseudoinverse/moore-penrose-pseudoinverse.md)

## Proof depends on

- [Real singular value decomposition](../singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/real-singular-value-decomposition.md)

## Related topics

- [Linear least squares](../generalized-inverses-and-least-squares/linear-least-squares/README.md): the QR route that avoids forming $A^{\mathsf T} A$.
- [Least squares and the normal equations](../../../ComputerScience/machine-learning/supervised-learning/least-squares-ridge-and-lasso-regression/rss-le-iff-normal.md)

## Sources

- T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*, online edition, Section 3.2, The normal equations: Definition 3.2.1 (normal equations), Definition 3.2.2 (pseudoinverse), Definition 3.2.3 (matrix condition number, rectangular case, $\kappa(\mathbf{A}) = \|\mathbf{A}\|_2\|\mathbf{A}^+\|_2$, infinite for rank less than $n$) and Theorem 3.2.4 (condition number in the normal equations) with the discussion of instability after it; and Section 7.3, Theorem 7.3.3 (SVD properties: $\|\mathbf{A}\|_2 = \sigma_1$ and $\kappa_2(\mathbf{A}) = \sigma_1/\sigma_r$). <https://fncbook.com/normaleqns>, <https://fncbook.com/svd>
- Y. Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003, Section 8.1, The Normal Equations, (8.8) (p. 260): $\mathrm{Cond}_2(A^{\mathsf T}A) = \mathrm{Cond}_2(A)^2$ for a square nonsingular $A$. <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>
- MIT 18.335J/6.7310J, *Introduction to Numerical Methods*, Fall 2025, Lecture 5: least-squares solutions of overdetermined systems, normal equations and pseudoinverse, QR factorization. <https://github.com/mitmath/18335/blob/b04d12e294ea84895413e7d096eb7c72ea8b912d/README.md>
