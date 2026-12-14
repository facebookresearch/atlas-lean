# Randomized Kaczmarz method converges in expectation

Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, and let $A$ be an $m \times n$ matrix over $\mathbb K$ with $m \ge n \ge 1$ and linearly independent columns. Let $a_i$ be the conjugate transpose of row $i$, so that $(Ay)_i = \langle a_i, y\rangle$, let $\|A\|_F = (\sum_i \|a_i\|_2^2)^{1/2}$ be its Frobenius norm, let $\sigma_{\min} > 0$ be its smallest [singular value](../singular-values/singular-values.md), and define the scaled condition number $\kappa(A) = \|A\|_F / \sigma_{\min}$. Let $x \in \mathbb{K}^n$ and $b = Ax$, so that the system $Ay = b$ is consistent with unique solution $x$. Fix $x_0 \in \mathbb{K}^n$ and let $i_0, i_1, \dots$ be independent random indices with

$$\Pr(i_k = i) = \frac{\|a_i\|_2^2}{\|A\|_F^2}, \qquad i = 1, \dots, m .$$

The randomized Kaczmarz iterates

$$x_{k+1} = x_k + \frac{b_{i_k} - (A x_k)_{i_k}}{\|a_{i_k}\|_2^2}\, a_{i_k},$$

(each the orthogonal projection of $x_k$ onto the solution set of the $i_k$-th equation; for a zero row that set is all of $\mathbb K^n$, and the update is the identity by the convention $z/0=0$) satisfy for every $k \ge 0$

$$\mathbb{E}\, \|x_k - x\|_2^2 \le \bigl(1 - \kappa(A)^{-2}\bigr)^k \|x_0 - x\|_2^2 .$$

Rows with $a_i = 0$ have probability $0$ and are almost surely never drawn. With the [pseudoinverse](../pseudoinverse/moore-penrose-pseudoinverse.md) $A^{+} = (A^*A)^{-1}A^*$, the scaled condition number satisfies $1 \le \kappa(A)/\sqrt{n} \le \|A\|_2 \|A^{+}\|_2$. For $n = 1$, $\kappa(A) = 1$ and one step solves the system almost surely. For $n \ge 2$ the bound is attained at every step simultaneously: for every $t \ge \sqrt n$ for which $m/t^2$ is an integer, some $m \times n$ matrix with linearly independent columns and $\kappa = t$, with a unit initial error, has equality for every $k$.

## Related topics

- [Projection methods for linear systems](../../../Analysis/numerical-analysis/stationary-iterative-methods/projection-methods-for-linear-systems/README.md): deterministic one-dimensional projection methods.
- [Randomized range finder](../randomized-range-finder/README.md): randomized low-rank approximation of a matrix through a Gaussian test matrix.
- [Conjugate gradient method](../conjugate-gradient-method/README.md): the convergence bound for conjugate gradients on real symmetric positive definite systems.

## Sources

- T. Strohmer and R. Vershynin, A randomized Kaczmarz algorithm with exponential convergence, *J. Fourier Anal. Appl.* 15 (2009), 262–278, <https://doi.org/10.1007/s00041-008-9030-4>; preprint arXiv:math/0702226v1 (2007), Section 1 (the condition numbers $k(A)$ and $\kappa(A) = \|A\|_F\|A^{-1}\|_2$ with the left inverse, and (3)), Section 2, Algorithm 1, Theorem 2, (5), and its proof (6)–(9), and Section 3.2 (the upper estimate is attained). <https://arxiv.org/abs/math/0702226> The explicit pseudoinverse formulation, the construction attaining the bound for every admissible $t$, the almost-sure exclusion of zero rows and the one-column conclusion are derived here.
- R. Barrett et al., *Templates for the Solution of Linear Systems: Building Blocks for Iterative Methods*, second edition, SIAM, 1994, Section 5.6, Row Projection Methods. <https://www.netlib.org/templates/templates.pdf>
