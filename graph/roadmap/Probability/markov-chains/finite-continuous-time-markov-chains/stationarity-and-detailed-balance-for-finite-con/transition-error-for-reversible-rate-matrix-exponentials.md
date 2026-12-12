# Transition error for reversible rate-matrix exponentials

Let $Q$ be a rate matrix on $\{1,\ldots,n\}$, $n\ge1$, in [detailed balance](is-detailed-balance.md) with a probability vector $\pi$ with all $\pi_i>0$. Set $D=\operatorname{diag}(\pi)$ and $S=D^{1/2}QD^{-1/2}$. For any invertible real $V$ and real diagonal $\Lambda$, let $X_A(t)=Ve^{t\Lambda}V^{-1}$ and $X_B(t)=Ve^{t\Lambda}V^{\mathsf T}$. For $X\in\{X_A,X_B\}$ and $t\ge0$,

$$\big| (e^{tQ})_{ij}-(D^{-1/2}X(t)D^{1/2})_{ij}\big|\le \sqrt{\frac{\pi_j}{\pi_i}}\,\|e^{tS}-X(t)\|_2.$$

The norm on the right is bounded by the corresponding [residual and Gram-defect estimate](matrix-exponential-error-from-approximate-eigenpairs.md). In particular, exact orthonormal eigenpairs of $S$ give the exact transition entries with either approximant.

## Depends on

- [Rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Detailed balance](is-detailed-balance.md)
- [Matrix exponential error from approximate eigenpairs](matrix-exponential-error-from-approximate-eigenpairs.md)
- [Finite transition function](../the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)

## Proof depends on

- [Spectral formula for a reversible rate matrix](symmetrized-spectral-formula-for-p-t-exp-tq-of-a.md)

## Proof

The reversible spectral formula gives real symmetric negative semidefinite $S$ and $e^{tQ}=D^{-1/2}e^{tS}D^{1/2}$. Hence the error in entry $(i,j)$ is $\sqrt{\pi_j/\pi_i}$ times entry $(i,j)$ of $M=e^{tS}-X(t)$. For standard unit vectors $e_i,e_j$, the bound $|e_i^{\mathsf T}Me_j|\le\|Me_j\|_2\le\|M\|_2$ gives the inequality. The residual theorem applies to $S$ and yields the two entrywise bounds.

## Examples

For the scalar check take $S=0$, $V=2$, $\Lambda=1$. This gives $R=-2$, $E=3$, $\kappa=1$, and $\|V^{-1}\|_2=1/2$. At $t=1$, the errors for $X_A$ and $X_B$ are $e-1$ and $4e-1$, against bounds $e$ and $4e$ respectively. At $t=0$ the $X_B$ error and its bound both equal $3$.

For a four-state check take $Q$ with diagonal $-3$ and off-diagonal $1$ (the unit-rate Jukes–Cantor matrix), with uniform $\pi$. Thus $S=Q$. An orthogonal diagonalizer is

$$U=\frac12\begin{pmatrix}1&1&1&1\\1&-1&1&-1\\1&1&-1&-1\\1&-1&-1&1\end{pmatrix},\qquad U^{\mathsf T}SU=\operatorname{diag}(0,-4,-4,-4).$$

Use $V=U\operatorname{diag}(21/20,1,1,19/20)$ and $\Lambda=\operatorname{diag}(0,-39/10,-4,-4)$. Then $\|R\|_2=1/10$, $\|E\|_2=41/400$, $\|V^{-1}\|_2=20/19$, $\kappa=21/19$, and $\lambda_+=0$. In the orthogonal basis $U$ the error matrices are diagonal. The norm of the first is $\delta(t)=e^{-39t/10}-e^{-4t}$; for the second it is $\max\{41/400,\delta(t),(39/400)e^{-4t}\}$. For example:

| $t$ | $X_A$ norm error | $X_A$ bound | $X_B$ norm error | $X_B$ bound |
| --- | ---: | ---: | ---: | ---: |
| $0$ | 0.000000 | 0.000000 | 0.102500 | 0.113289 |
| $1/4$ | 0.009313 | 0.029086 | 0.102500 | 0.142375 |
| $1/2$ | 0.006939 | 0.058172 | 0.102500 | 0.171461 |
| $1$ | 0.001926 | 0.116343 | 0.102500 | 0.229633 |

The table uses the exact diagonal expressions and rounds to six decimals. The second error does not disappear as the transient modes decay, because the non-orthonormal basis rescales the constant mode in $X_B$.

## Sources

- C. Moler and C. Van Loan, *Nineteen Dubious Ways to Compute the Exponential of a Matrix, Twenty-Five Years Later*, SIAM Review 45 (2003), 3–49, Method 14 (eigenvector exponentials). The reversible coordinate estimate and the numerical checks are derived above.
