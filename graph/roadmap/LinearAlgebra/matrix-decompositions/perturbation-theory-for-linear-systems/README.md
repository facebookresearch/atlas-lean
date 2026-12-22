# Perturbation theory for linear systems

How much can the solution of $Ax = b$ change when $A$ and $b$ change? The answer is governed by the condition number $\kappa(A) = \|A\|\,\|A^{-1}\|$ of an invertible $A$: if $Ax = b$ with $b \ne 0$ and $\|E\|\,\|A^{-1}\| < 1$, then $A - E$ is invertible, and the solution $x + \delta x$ of $(A - E)(x + \delta x) = b + f$ satisfies

$$\frac{\|\delta x\|}{\|x\|} \le \frac{\kappa(A)}{1 - \|E\|\,\|A^{-1}\|} \left(\frac{\|f\|}{\|b\|} + \frac{\|E\|}{\|A\|}\right).$$

Together with backward stability (the computed solution exactly solves a system whose data differ from $A$ and $b$ by a few units of roundoff relative to their size), this bounds the error of a computed solution by about $\kappa(A)$ times the machine precision. In the 2-norm, $1/\kappa(A)$ is exactly the relative distance from $A$ to the nearest singular matrix, and the backward error of an approximate solution $\hat x \ne 0$ is its residual $\|A\hat x - b\|$ divided by $\|\hat x\|$.

The condition number bound and the backward error follow J. W. Demmel's graduate course (Math 221, UC Berkeley, Lecture 3 notes of 10 September 2024; course text J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997). They hold for bounded operators on Banach spaces, and the 2-norm results on inner product spaces (the distance to the nearest singular operator on nonzero finite-dimensional ones), which include square matrices with an operator norm. The condition number of the normal equations for real $m \times n$ matrices with $m > n$ follows T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*, Section 3.2; the square nonsingular case follows Y. Saad, *Iterative Methods for Sparse Linear Systems*, Section 8.1.
- [Condition number bound for linear systems](condition-number-bound/README.md)
- [Backward error of an approximate solution](backward-error/README.md)
- [Condition number of the normal equations](condition-number-of-the-normal-equations.md)

## Related topics

- [Rounding error analysis](../../../ComputerScience/algebraic-and-numerical-algorithms/floating-point-arithmetic-and-rounding/rounding-error-analysis/README.md): backward error bounds for floating-point dot products, matrix products and LU factorization, which this theory turns into forward error bounds.
- [Bauer–Fike theorem](../../../Analysis/operator-theory/eigenvalue-inequalities/bauer-fike-theorem/README.md): perturbation theory for eigenvalues.
- [Singular value decomposition](../singular-values-svd-and-polar-decomposition/singular-value-decomposition/README.md): in the 2-norm $\kappa_2(A) = \sigma_{\max}/\sigma_{\min}$.
