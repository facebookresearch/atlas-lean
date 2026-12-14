# Condition number of the normal equations

For a real $m \times n$ matrix $A$ with $m \ge n \ge 1$, let $\sigma_1 \ge \dots \ge \sigma_n \ge 0$ be its [singular values](../singular-values/singular-values.md), the square roots of the eigenvalues of $A^{\mathsf T} A$, and define the $2$-norm condition number of $A$ by $\kappa(A) = \sigma_1/\sigma_n$ when $\sigma_n > 0$, that is, when the columns of $A$ are linearly independent, and $\kappa(A) = \infty$ otherwise; for full column rank this is $\|A\|_2 \|A^+\|_2$ with the [pseudoinverse](../pseudoinverse/moore-penrose-pseudoinverse.md) $A^+ = (A^{\mathsf T}A)^{-1}A^{\mathsf T}$, and for $m = n$ it is the [condition number of a square matrix](../condition-numbers-of-sign-matrices/condition-number.md). Then the $n \times n$ matrix $A^{\mathsf T} A$ of the normal equations $A^{\mathsf T} A x = A^{\mathsf T} b$ satisfies

$$\kappa(A^{\mathsf T} A) = \kappa(A)^2 ,$$

with the convention $\infty^2 = \infty$, including the rank-deficient case.

## Related topics

- [Linear least squares](../linear-least-squares/README.md): the QR route that avoids forming $A^{\mathsf T} A$.
- [Least squares and the normal equations](../../../ComputerScience/machine-learning/supervised-learning/least-squares-ridge-and-lasso-regression/rss-le-iff-normal.md): $\theta_0$ minimizes the residual sum of squares exactly when $X^\top X \theta_0 = X^\top y$.

## Sources

- T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*, online edition, Section 3.2, The normal equations: Definition 3.2.1 (normal equations), Definition 3.2.2 (pseudoinverse), Definition 3.2.3 (matrix condition number, rectangular case, $\kappa(\mathbf{A}) = \|\mathbf{A}\|_2\|\mathbf{A}^+\|_2$, infinite for rank less than $n$) and Theorem 3.2.4 (condition number in the normal equations) with the discussion of instability after it; and Section 7.3, Theorem 7.3.3 (SVD properties: $\|\mathbf{A}\|_2 = \sigma_1$ and $\kappa_2(\mathbf{A}) = \sigma_1/\sigma_r$). Theorem 3.2.4 is stated for $m > n$; the rectangular result for $m \ge n$, including rank loss, is derived here. <https://fncbook.com/normaleqns>, <https://fncbook.com/svd>
- Y. Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003, Section 8.1, The Normal Equations, (8.8) (p. 260): $\mathrm{Cond}_2(A^{\mathsf T}A) = \mathrm{Cond}_2(A)^2$ for a square nonsingular $A$; the singular square case uses the infinity convention. <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>
- MIT 18.335J/6.7310J, *Introduction to Numerical Methods*, Fall 2025, Lecture 5: least-squares solutions of overdetermined systems, normal equations and pseudoinverse, QR factorization. <https://github.com/mitmath/18335/blob/b04d12e294ea84895413e7d096eb7c72ea8b912d/README.md>
