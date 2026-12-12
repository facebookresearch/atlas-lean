# Logarithm of the characteristic polynomial of a random matrix

The centered log-characteristic polynomial field of a unitary or Hermitian random matrix evaluates $\log|\det(I - e^{-i\theta} U_N)|$ on the circle or $\log|\det(H_N - E I)| - N \int \log|E - x|\, d\nu(x)$ on the real axis, forming a singular random field with logarithmic correlations.

Fix an integer $N \ge 1$.

1. **Circular (unitary) log-characteristic polynomial:** For an $N \times N$ unitary matrix $U_N \in U(N)$ with eigenangles $e^{i\theta_1}, \dots, e^{i\theta_N}$, its **log-characteristic polynomial field** on the unit circle $S^1 \cong \mathbb{R} / 2\pi\mathbb{Z}$ is defined (away from $\{\theta_1, \dots, \theta_N\}$) by

    $$
    X_N^{\mathrm{CUE}}(\theta) := \log\bigl|\det(I - e^{-i\theta} U_N)\bigr| = \sum_{j=1}^N \log\bigl|1 - e^{i(\theta_j - \theta)}\bigr|, \qquad \theta \in [0, 2\pi),
    $$

    with complex logarithm $\log\det(I - e^{-i\theta} U_N) = \sum_{j=1}^N \log(1 - e^{i(\theta_j - \theta)})$ regularized radially by evaluating at $r e^{-i\theta}$ ($0 < r < 1$).

2. **Hermitian (GUE / Wigner) log-characteristic polynomial:** For an $N \times N$ Hermitian random matrix $H_N$ with real eigenvalues $\lambda_1 \le \dots \le \lambda_N$ and macroscopic equilibrium density $\nu$ (for Wigner matrices, the semicircle law $\rho_{\mathrm{sc}}(x)\,dx$), define the principal logarithm continuous from the upper half-plane $\mathbb{C}_+$ ($\operatorname{Im} \log(E - \lambda) = \pi \mathbf{1}_{\lambda > E}$). The **centered log-characteristic polynomial field** is

    $$
    L_N(E) := \sum_{j=1}^N \log(E - \lambda_j) - N \int_{\mathbb{R}} \log(E - x)\, d\nu(x), \qquad E \in \mathbb{R} \setminus \{\lambda_1, \dots, \lambda_N\},
    $$

    whose real part $\operatorname{Re} L_N(E) = \log|\det(H_N - E I)| - N \int \log|E - x|\, d\nu(x)$ encodes the log-modulus and whose imaginary part $\operatorname{Im} L_N(E) = \pi\bigl(\#\{j : \lambda_j > E\} - N\nu((E, \infty))\bigr)$ is $\pi$ times the eigenvalue counting fluctuation.

## Depends on

- [Empirical spectral measure of a Hermitian matrix](../empirical-spectral-measure-herm.md)
- [Semicircle distribution defined by its density](../semicircle-real.md)
- [Logarithmic potential of a planar probability measure](../spectral-laws-and-dyson-bm/logarithmic-potential-and-girko-hermitization.md)

## Proof depends on

- [Empirical spectral measure of a Hermitian matrix](../empirical-spectral-measure-herm.md)
- [Semicircle distribution defined by its density](../semicircle-real.md)
- [Logarithmic potential of a planar probability measure](../spectral-laws-and-dyson-bm/logarithmic-potential-and-girko-hermitization.md)

## Sources

- C. P. Hughes, J. P. Keating, and N. O'Connell, *On the characteristic polynomial of a random unitary matrix*, Comm. Math. Phys. 220 (2001), no. 2, 429–451, [DOI](https://doi.org/10.1007/s002200100453), Section 1.
- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), no. 1, 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), Section 1.2, equation (1.5).
