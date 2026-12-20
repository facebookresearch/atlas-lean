# Randomized Kaczmarz method converges in expectation

Let $A$ be a real $m \times n$ matrix with $m \ge n$ and linearly independent columns, with rows $a_1^{\mathsf T}, \dots, a_m^{\mathsf T}$ and Frobenius norm $\|A\|_F = (\sum_i \|a_i\|_2^2)^{1/2}$, let $\sigma_{\min} > 0$ be its smallest [singular value](../singular-values-svd-and-polar-decomposition/singular-values/singular-values.md), and define the scaled condition number $\kappa(A) = \|A\|_F / \sigma_{\min}$. Let $x \in \mathbb{R}^n$ and $b = Ax$, so that the system $Ay = b$ is consistent with unique solution $x$. Fix $x_0 \in \mathbb{R}^n$ and let $i_0, i_1, \dots$ be independent random indices with

$$\Pr(i_k = i) = \frac{\|a_i\|_2^2}{\|A\|_F^2}, \qquad i = 1, \dots, m .$$

The randomized Kaczmarz iterates

$$x_{k+1} = x_k + \frac{b_{i_k} - a_{i_k}^{\mathsf T} x_k}{\|a_{i_k}\|_2^2}\, a_{i_k},$$

each the orthogonal projection of $x_k$ onto the hyperplane of solutions of the $i_k$-th equation, satisfy for every $k \ge 0$

$$\mathbb{E}\, \|x_k - x\|_2^2 \le \bigl(1 - \kappa(A)^{-2}\bigr)^k \|x_0 - x\|_2^2 .$$

Rows with $a_i = 0$ have probability $0$ and are never used. The rate does not depend on the number $m$ of equations, only on the scaled condition number, which satisfies $1 \le \kappa(A)/\sqrt{n} \le \|A\|_2 \|A^{+}\|_2$. The bound is attained, with equality for every $k$, for suitable systems with any numbers $m \ge n \ge 2$ of equations and unknowns and any value $\kappa(A) \ge \sqrt n$ for which $m/\kappa(A)^2$ is an integer (Section 3.2 of the source); for $n = 1$ every such $A$ has $\kappa(A) = 1$ and one step solves the system. The same holds verbatim for complex systems with the Hermitian inner product.

Proof: since $x$ solves every equation, $x_{k+1} - x$ is orthogonal to $x_{k+1} - x_k$, so $\|x_{k+1} - x\|^2 = \|x_k - x\|^2 - |\langle x_k - x, Z\rangle|^2$ with $Z = a_{i_k}/\|a_{i_k}\|_2$. Conditionally on $x_k$, $\mathbb{E}\,|\langle z, Z\rangle|^2 = \|Az\|_2^2/\|A\|_F^2 \ge \kappa(A)^{-2}\|z\|_2^2$ for every $z$, because $\|Az\|_2 \ge \sigma_{\min}\|z\|_2$. Taking expectations and inducting gives the bound.

## Depends on

- [Singular values of a linear map](../singular-values-svd-and-polar-decomposition/singular-values/singular-values.md)
- [Pseudoinverse of a linear map](../generalized-inverses-and-least-squares/pseudoinverse/moore-penrose-pseudoinverse.md)

## Proof depends on

- [Real singular value decomposition](../singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/real-singular-value-decomposition.md)

## Related topics

- [Projection methods for linear systems](../../../Analysis/numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/projection-methods-for-linear-systems/README.md): deterministic one-dimensional projection methods.
- [Randomized range finder](../randomized-range-finder/README.md)
- [Conjugate gradient method](../iterative-methods-for-linear-systems/conjugate-gradient-method/README.md): the comparison the source makes for overdetermined systems, through the normal equations.

## Sources

- T. Strohmer and R. Vershynin, A randomized Kaczmarz algorithm with exponential convergence, *J. Fourier Anal. Appl.* 15 (2009), 262–278, DOI 10.1007/s00041-008-9030-4; preprint arXiv:math/0702226v1 (2007), Section 1 (the condition numbers $k(A)$ and $\kappa(A) = \|A\|_F\|A^{-1}\|_2$ with the left inverse, and (3)), Section 2, Algorithm 1, Theorem 2, (5), and its proof (6)–(9), and Section 3.2 (the upper estimate is attained).
- R. Barrett et al., *Templates for the Solution of Linear Systems: Building Blocks for Iterative Methods*, second edition, SIAM, 1994, Section 5.6, Row Projection Methods. <https://www.netlib.org/templates/templates.pdf>
