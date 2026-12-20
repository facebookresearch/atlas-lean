# The 2x2 Gaussian unitary ensemble and its decoupled diagonal model

The $2 \times 2$ unnormalized Gaussian unitary ensemble (GUE) is the random Hermitian matrix $H = \begin{pmatrix} x & u + iv \\ u - iv & y \end{pmatrix}$ with independent real entries $x, y \sim \mathcal{N}(0, 1)$ and $u, v \sim \mathcal{N}(0, 1/2)$, contrasted with the decoupled diagonal matrix $H_0 = \operatorname{diag}(x, y)$ obtained by setting $u = v = 0$.

Let $x, y, u, v$ be independent real Gaussian random variables on a probability space with laws

$$
x, y \sim \mathcal{N}(0, 1), \qquad u, v \sim \mathcal{N}\!\left(0, \frac{1}{2}\right).
$$

The **$2 \times 2$ Gaussian unitary ensemble** (in the unit-variance normalization, differing from the $N$-normalized GUE by the factor $\sqrt{2}$) is the random $2 \times 2$ complex Hermitian matrix

$$
H := \begin{pmatrix} x & u + iv \\ u - iv & y \end{pmatrix},
$$

whose joint entry density with respect to Lebesgue measure on $\mathbb{R}^4$ is $(2\pi)^{-2} \cdot 2 \exp\bigl(-\frac{1}{2}(x^2 + y^2) - u^2 - v^2\bigr) = \frac{1}{2\pi^2} \exp\bigl(-\frac{1}{2}\operatorname{tr}(H^2)\bigr)$. Its ordered real eigenvalues $\lambda_1 \ge \lambda_2$ are

$$
\lambda_1 = \frac{x + y}{2} + \frac{1}{2}\sqrt{(x - y)^2 + 4(u^2 + v^2)}, \qquad \lambda_2 = \frac{x + y}{2} - \frac{1}{2}\sqrt{(x - y)^2 + 4(u^2 + v^2)},
$$

with eigenvalue gap $\Delta := \lambda_1 - \lambda_2 = \sqrt{(x - y)^2 + 4(u^2 + v^2)} \ge 0$. Setting the off-diagonal coupling to zero ($u = v = 0$) defines the **decoupled diagonal Gaussian matrix** $H_0 := \operatorname{diag}(x, y)$, whose ordered eigenvalues are $\max(x, y)$ and $\min(x, y)$ with gap $\Delta_0 := |x - y|$.

## Depends on

- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md)
- [The multivariate Gaussian density](../../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-eq-with-density.md)

## Proof depends on

- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md)
- [The multivariate Gaussian density](../../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-eq-with-density.md)

## Sources

- M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Academic Press (2004), [Academic Press](https://shop.elsevier.com/books/random-matrices/mehta/978-0-12-088409-4), Chapter 1, Section 1.5 and Chapter 3.
- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 2, Section 2.5.
- T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132, American Mathematical Society (2012), [AMS](https://doi.org/10.1090/gsm/132), Chapter 2, Section 2.6.
