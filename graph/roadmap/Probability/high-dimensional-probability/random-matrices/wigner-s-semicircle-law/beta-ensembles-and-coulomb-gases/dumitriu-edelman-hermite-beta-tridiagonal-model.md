# Dumitriu–Edelman tridiagonal matrix model for Gaussian beta-ensembles

For every real $\beta > 0$ and every $N \ge 1$, the eigenvalues of the symmetric tridiagonal random matrix $H_\beta$ with independent $\mathcal{N}(0, 1)$ diagonal entries and $\frac{1}{\sqrt{2}}\chi_{(N-k)\beta}$ subdiagonal entries follow the Gaussian $\beta$-ensemble.

Fix an integer $N \ge 1$ and any real parameter $\beta > 0$. Let $a_1, \dots, a_N$ and $b_1, \dots, b_{N-1}$ be mutually independent real random variables with distributions

$$
a_k \sim \mathcal{N}(0, 2) \quad (1 \le k \le N), \qquad b_k \sim \chi_{(N - k)\beta} \quad (1 \le k \le N - 1),
$$

where $\chi_r$ ($r > 0$) denotes the positive square root of a chi-square random variable with $r$ degrees of freedom (density $\frac{2^{1 - r/2}}{\Gamma(r/2)} x^{r - 1} e^{-x^2/2}$ on $(0, \infty)$). Form the $N \times N$ real symmetric tridiagonal matrix

$$
H_\beta := \frac{1}{\sqrt{2}} \begin{pmatrix} a_1 & b_1 & & \\ b_1 & a_2 & \ddots & \\ & \ddots & \ddots & b_{N-1} \\ & & b_{N-1} & a_N \end{pmatrix}.
$$

Then:

1. **Joint eigenvalue law:** Almost surely $H_\beta$ has $N$ distinct real eigenvalues $(\lambda_1, \dots, \lambda_N)$, whose unordered joint density on $\mathbb{R}^N$ is proportional to $\prod_{1 \le i < j \le N} |\lambda_i - \lambda_j|^\beta \exp\bigl(-\frac{1}{2}\sum_{i=1}^N \lambda_i^2\bigr)$. Equivalently, the eigenvalues of the rescaled matrix $\widetilde{H}_\beta := \sqrt{\frac{2}{\beta N}}\, H_\beta$ follow the normalized Gaussian $\beta$-ensemble with density proportional to $\prod_{i < j} |\mu_i - \mu_j|^\beta \exp\bigl(-\frac{\beta N}{4}\sum_{i=1}^N \mu_i^2\bigr)$.
2. **Spectral weights:** The squared first entries $(q_1^2, \dots, q_N^2)$ of the unit eigenvectors of $H_\beta$ are independent of the eigenvalues and follow the symmetric Dirichlet distribution $\operatorname{Dir}(\beta/2, \dots, \beta/2)$ on the simplex.

## Depends on

- [The Gaussian β-ensemble](../../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md)
- [Chi-square distribution](../../../../distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-measure.md)
- [General one-dimensional beta-ensemble with confining potential](general-one-dimensional-beta-ensemble.md)

## Proof depends on

- [The Gaussian β-ensemble](../../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md)
- [Chi-square distribution](../../../../distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-measure.md)
- [General one-dimensional beta-ensemble with confining potential](general-one-dimensional-beta-ensemble.md)
- [A Householder reflection maps a vector to a multiple of the first unit vector](../../../../../LinearAlgebra/matrix-decompositions/qr-and-unitary-factorizations/qr-factorization/householder-reflection-maps-a-vector-to-a-multiple-of-e1.md)

## Sources

- I. Dumitriu and A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002), no. 11, 5830–5847, [DOI](https://doi.org/10.1063/1.1507823), Section II, Theorem 2.12.
- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 4, Section 4.5, Theorem 4.5.4.
