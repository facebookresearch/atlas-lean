# Convergence of MINRES for positive definite matrices

Let $A$ be a real symmetric positive definite $n\times n$ matrix with $n\ge 1$, and let $0\ne b\in\mathbb R^n$. Starting from $x_0=0$, let $x_m$ be a MINRES iterate at step $m\ge 0$: it is a [residual-minimizing iterate](is-gmresiterate.md) for $Ax=b$ on the [Krylov subspace](../conjugate-gradient-method/krylov.md) spanned by $b,Ab,\ldots,A^{m-1}b$. At $m=0$ this subspace is $\{0\}$.

Writing $\kappa=\lambda_{\max}(A)/\lambda_{\min}(A)$ for the [spectral condition number](../conjugate-gradient-method/cond-num.md), the relative Euclidean residual satisfies

$$\frac{\|b-Ax_m\|_2}{\|b\|_2}\le 2\left(\frac{\sqrt{\kappa}-1}{\sqrt{\kappa}+1}\right)^m.$$

A zeroth power is $1$, including when $\kappa=1$.

## Related topics

- [The conjugate gradient error bound in terms of the condition number](../conjugate-gradient-method/energy-norm-iterate-sub-le-cond-num.md): the corresponding estimate in the energy norm of the error.
- [Polynomial action bound for symmetric matrices](polynomial-action-bound-for-symmetric-matrices.md)
- [Normalized Chebyshev bound on a positive interval](../../../Analysis/approximation-theory/minimax-property-of-the-chebyshev-polynomials/normalized-chebyshev-bound-on-a-positive-interval.md)
- [GMRES residual bound for diagonalizable matrices](gmres-residual-bound-for-diagonalizable-matrices.md)

## Sources

- T. A. Driscoll and R. J. Braun, [*Fundamentals of Numerical Computation*](https://fncbook.com/minrescg), online edition, §8.6.2 (MINRES residual minimization) and Theorem 8.6.2, equation (8.6.10) (the definite-case estimate).
- R. Barrett et al., [*Templates for the Solution of Linear Systems*](https://www.netlib.org/templates/templates.pdf), 2nd ed., SIAM, 1994, §2.3.2, pp. 15–16, for Euclidean residual minimization over the Krylov subspace.
