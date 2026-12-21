# Polynomial action bound for symmetric matrices

Let $A$ be a real symmetric $n\times n$ matrix, with $n\ge 1$, and list its eigenvalues $\lambda_1,\ldots,\lambda_n$ with multiplicity. For every real polynomial $p$ and every vector $v\in\mathbb R^n$,

$$\|p(A)v\|_2\le \left(\max_{1\le i\le n}|p(\lambda_i)|\right)\|v\|_2.$$

Here the vector norm is Euclidean, and $p(A)$ is evaluated using matrix multiplication, with the constant coefficient multiplying the identity. No positivity assumption on $A$ or normalization of $p$ is required.

## Informally uses

- [Spectral theorem for normal matrices](../../../eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md): a real symmetric matrix has an orthonormal eigenbasis.

## Sources

- Y. Saad, [*Iterative Methods for Sparse Linear Systems*](https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf), 2nd ed., SIAM, 2003, §6.11.4, proof of Proposition 6.32, pp. 216–217, for the bound $\|p(A)v\|_2\le\kappa_2(X)\max_i|p(\lambda_i)|\,\|v\|_2$ when $A=X\Lambda X^{-1}$ is diagonalizable and $p(0)=1$. The case of a real symmetric matrix, where an orthonormal eigenbasis gives $\kappa_2(X)=1$, and the extension to all polynomials are derived here.
