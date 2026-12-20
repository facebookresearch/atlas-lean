# Dumitriu–Edelman bidiagonal matrix model for Laguerre beta-ensembles

For every real $\beta > 0$, integer $N \ge 1$, and parameter $a > \frac{\beta}{2}(N - 1)$, the eigenvalues of $L_\beta = B_\beta B_\beta^{\mathsf T}$ for a bidiagonal matrix $B_\beta$ with independent $\chi$-distributed entries follow the Laguerre (Wishart) $\beta$-ensemble on $(0, \infty)^N$.

Fix an integer $N \ge 1$, a real inverse temperature $\beta > 0$, and a real shape parameter $a > \frac{\beta}{2}(N - 1)$. Let $x_1, \dots, x_N$ and $y_1, \dots, y_{N-1}$ be mutually independent positive random variables with $\chi$ distributions

$$
x_k \sim \chi_{2a - (k - 1)\beta} \quad (1 \le k \le N), \qquad y_k \sim \chi_{(N - k)\beta} \quad (1 \le k \le N - 1),
$$

note that $2a - (k - 1)\beta \ge 2a - (N - 1)\beta > 0$ for all $1 \le k \le N$ and $(N - k)\beta > 0$ for all $1 \le k \le N - 1$. Define the $N \times N$ lower bidiagonal matrix $B_\beta$ with $(B_\beta)_{k,k} = x_k$, $(B_\beta)_{k+1,k} = y_k$, and all other entries zero, and form the symmetric positive-definite tridiagonal matrix $L_\beta := B_\beta B_\beta^{\mathsf T}$. Then:

1. **Joint eigenvalue law:** Almost surely $L_\beta$ has $N$ distinct positive eigenvalues $(\lambda_1, \dots, \lambda_N) \in (0, \infty)^N$, whose unordered joint density on $(0, \infty)^N$ is proportional to

    $$
    \prod_{1 \le i < j \le N} |\lambda_i - \lambda_j|^\beta \prod_{i=1}^N \lambda_i^{a - 1 - \frac{\beta}{2}(N - 1)} \exp\!\left(-\frac{1}{2} \sum_{i=1}^N \lambda_i\right).
    $$

2. **Spectral weights:** The squared first entries $(q_1^2, \dots, q_N^2)$ of the unit eigenvectors of $L_\beta$ are independent of the eigenvalues and follow the symmetric Dirichlet distribution $\operatorname{Dir}(\beta/2, \dots, \beta/2)$.

## Depends on

- [Chi-square distribution](../../../../distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-measure.md)
- [General one-dimensional beta-ensemble with confining potential](general-one-dimensional-beta-ensemble.md)

## Proof depends on

- [Chi-square distribution](../../../../distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-measure.md)
- [General one-dimensional beta-ensemble with confining potential](general-one-dimensional-beta-ensemble.md)
- [A Householder reflection maps a vector to a multiple of the first unit vector](../../../../../LinearAlgebra/matrix-decompositions/qr-and-unitary-factorizations/qr-factorization/householder-reflection-maps-a-vector-to-a-multiple-of-e1.md)

## Sources

- I. Dumitriu and A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002), no. 11, 5830–5847, [DOI](https://doi.org/10.1063/1.1507823), Section III, Theorem 3.4.
- P. J. Forrester, *Log-Gases and Random Matrices*, London Mathematical Society Monographs 34, Princeton University Press (2010), [Princeton University Press](https://doi.org/10.1515/9781400835416), Chapter 1, Section 1.9, Proposition 1.9.3.
