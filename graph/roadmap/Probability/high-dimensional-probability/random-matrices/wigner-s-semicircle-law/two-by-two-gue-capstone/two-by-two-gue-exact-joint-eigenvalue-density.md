# Exact joint eigenvalue density of the 2x2 GUE

For the $2 \times 2$ GUE matrix $H = \begin{pmatrix} x & u + iv \\ u - iv & y \end{pmatrix}$ with independent $x, y \sim \mathcal{N}(0, 1)$ and $u, v \sim \mathcal{N}(0, 1/2)$, the ordered eigenvalues $(\lambda_1, \lambda_2)$ have exact joint density $\frac{1}{2\pi} (\lambda_1 - \lambda_2)^2 \exp\bigl(-\frac{\lambda_1^2 + \lambda_2^2}{2}\bigr)$ on $\{\lambda_1 > \lambda_2\}$.

Let $H = \begin{pmatrix} x & u + iv \\ u - iv & y \end{pmatrix}$ be the $2 \times 2$ GUE matrix with independent $x, y \sim \mathcal{N}(0, 1)$ and $u, v \sim \mathcal{N}(0, 1/2)$. Then almost surely $\lambda_1 > \lambda_2$, and:

1. **Independence of trace and gap:** Set $T := \lambda_1 + \lambda_2 = x + y$ and $\Delta := \lambda_1 - \lambda_2 = \sqrt{(x - y)^2 + 4u^2 + 4v^2}$. Then $T \sim \mathcal{N}(0, 2)$ and $\Delta / \sqrt{2} \sim \chi_3$ are independent, with exact densities

    $$
    f_T(T) = \frac{1}{2\sqrt{\pi}} e^{-T^2 / 4} \quad (T \in \mathbb{R}), \qquad f_\Delta(\Delta) = \frac{1}{2\sqrt{\pi}}\, \Delta^2 e^{-\Delta^2 / 4} \quad (\Delta > 0).
    $$

2. **Exact joint eigenvalue density:** Under the linear bijection $(T, \Delta) = (\lambda_1 + \lambda_2, \lambda_1 - \lambda_2)$ of Jacobian determinant $|\det\frac{\partial(T,\Delta)}{\partial(\lambda_1,\lambda_2)}| = 2$ and identity $T^2 + \Delta^2 = 2(\lambda_1^2 + \lambda_2^2)$, the ordered pair $(\lambda_1, \lambda_2)$ has exact probability density on $\{(\lambda_1, \lambda_2) \in \mathbb{R}^2 : \lambda_1 > \lambda_2\}$ given by

    $$
    p_{\mathrm{ord}}(\lambda_1, \lambda_2) = \frac{1}{2\pi} (\lambda_1 - \lambda_2)^2 \exp\!\left(-\frac{\lambda_1^2 + \lambda_2^2}{2}\right).
    $$

    Symmetrizing over the two permutations gives the unordered joint density $p_{\mathrm{unord}}(\lambda_1, \lambda_2) = \frac{1}{4\pi}(\lambda_1 - \lambda_2)^2 \exp\bigl(-\frac{\lambda_1^2 + \lambda_2^2}{2}\bigr)$ on $\mathbb{R}^2$.

## Depends on

- [The 2x2 Gaussian unitary ensemble and its decoupled diagonal model](two-by-two-gue-and-decoupled-ensemble.md)
- [Chi-square distribution](../../../../distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-measure.md)

## Proof depends on

- [The 2x2 Gaussian unitary ensemble and its decoupled diagonal model](two-by-two-gue-and-decoupled-ensemble.md)
- [Chi-square distribution](../../../../distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-measure.md)
- [The multivariate Gaussian density](../../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-eq-with-density.md)

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 2, Section 2.5, Theorem 2.5.2 (specialized to $N = 2$, $\beta = 2$).
- P. J. Forrester, *Log-Gases and Random Matrices*, London Mathematical Society Monographs 34, Princeton University Press (2010), [Princeton University Press](https://doi.org/10.1515/9781400835416), Chapter 1, Section 1.3.
