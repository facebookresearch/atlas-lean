# GMRES residual bound for diagonalizable matrices

Let $A$ be a real $n \times n$ matrix that is diagonalizable over $\mathbb{C}$, $A = X \Lambda X^{-1}$ with $X$ an invertible complex matrix and $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_n)$, and let $\kappa_2(X) = \|X\|_2 \|X^{-1}\|_2$. Let $b, x_0 \in \mathbb{R}^n$, $r_0 = b - A x_0$ and $m \in \mathbb{N}$, and put

$$\epsilon(m) = \min_{\substack{p \in \mathcal{P}_m \\ p(0) = 1}} \ \max_{i = 1, \dots, n} |p(\lambda_i)|,$$

the minimum over real polynomials $p$ of degree at most $m$ with $p(0) = 1$. Then every $m$-th [GMRES iterate](is-gmresiterate.md) $x_m$ for $Ax = b$ from $x_0$ satisfies

$$\|b - A x_m\|_2 \le \kappa_2(X)\, \epsilon(m)\, \|r_0\|_2 .$$

Allowing complex polynomials gives the same $\epsilon(m)$: the spectrum of a real matrix is closed under conjugation, so replacing $p$ by the average of $p$ and the polynomial with conjugated coefficients does not increase the maximum. For a normal matrix $X$ can be taken unitary, $\kappa_2(X) = 1$, and the bound depends on the eigenvalues alone; for a far from normal matrix $\kappa_2(X)$ can be large and the eigenvalues alone need not describe the convergence.

Proof: for each admissible $p$ the vector $y = x_0 + q(A) r_0$ with $1 - \lambda q(\lambda) = p(\lambda)$ lies in $x_0 + \mathcal{K}_m(A, r_0)$ and has residual $p(A) r_0 = X p(\Lambda) X^{-1} r_0$, of norm at most $\|X\|_2 \|X^{-1}\|_2 \max_i |p(\lambda_i)|\, \|r_0\|_2$. The GMRES iterate has residual no larger than that of any such $y$.

## Expansion

Statement prerequisites:

- [GMRES iterate](is-gmresiterate.md)

Proof prerequisites:

- [The GMRES polynomial bound](rss-le-of-is-gmresiterate.md)

## Related topics

- [Bauer–Fike theorem for diagonalizable matrices](../../../../Analysis/operator-theory/eigenvalue-inequalities/bauer-fike-theorem/exists-norm-sub-le-of-mem-spectrum-add.md): the same factor $\kappa_2(X)$ in eigenvalue perturbation.
- [Convergence of MINRES for positive definite matrices](minres-residual-bound-for-positive-definite-matrices.md)

## Sources

- Y. Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003, Section 6.11.4, Convergence of GMRES: Lemma 6.31 and Proposition 6.32 with its proof. <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>
- MIT 18.335J/6.7310J, *Introduction to Numerical Methods*, Fall 2025, Lecture 17: GMRES as a projection problem and a least-squares problem; convergence of GMRES. <https://github.com/mitmath/18335/blob/b04d12e294ea84895413e7d096eb7c72ea8b912d/README.md>
