# Semicircle logarithmic potential and GOE extreme-eigenvalue rate function

The logarithmic potential of the semicircle law on $[-\sqrt{2}, \sqrt{2}]$ has an exact closed form, whose correction outside the support is the Ben Arous–Dembo–Guionnet large-deviation rate function for the extreme eigenvalues of $\mathrm{GOE}^N$.

Let $N \ge 2$, and let $M_{N-1} \sim \mathrm{GOE}^{N-1}$ and $M_N \sim \mathrm{GOE}^N$ be real symmetric GOE matrices normalized so that $\operatorname{Var}((M_n)_{ij}) = (1 + \delta_{ij}) / (2n)$ (limiting semicircle support $[-\sqrt{2}, \sqrt{2}]$ with density $\rho_{\mathrm{sc}}(y) = \frac{1}{\pi}\sqrt{(2 - y^2)_+}$). Let $\lambda_0^N \le \lambda_1^N \le \dots \le \lambda_{N-1}^N$ be the ordered eigenvalues of $M_N$ and let $\rho_N(x) := \frac{1}{N} \sum_{k = 0}^{N - 1} f_{\lambda_k^N}(x)$ be the mean empirical spectral density of $M_N$ (satisfying $\int_{\mathbb{R}} \rho_N(x)\, dx = 1$).

**Lemma (Auffinger–Ben Arous–Černý, 2013, §4).**

1. (Semicircle logarithmic potential and GOE edge rate function.) The logarithmic potential of the semicircle law $\rho_{\mathrm{sc}}(y) = \frac{1}{\pi}\sqrt{(2 - y^2)_+}$ on $[-\sqrt{2}, \sqrt{2}]$ has the exact closed form

$$
\Omega(x) := \int_{-\sqrt{2}}^{\sqrt{2}} \log|x - y|\, \rho_{\mathrm{sc}}(y)\, dy
= \begin{cases}
\dfrac{x^2}{2} - \dfrac{1}{2} - \dfrac{1}{2}\log 2, & |x| \le \sqrt{2}, \\[8pt]
\dfrac{x^2}{2} - \dfrac{1}{2} - \dfrac{1}{2}\log 2 - J_1(|x|), & |x| > \sqrt{2},
\end{cases}
$$

where $J_1(z) := \int_{\sqrt{2}}^{z} \sqrt{t^2 - 2}\, dt = \frac{1}{2} z \sqrt{z^2 - 2} - \log\bigl((z + \sqrt{z^2 - 2})/\sqrt{2}\bigr)$ for $z \ge \sqrt{2}$ is the Ben Arous–Dembo–Guionnet large-deviation rate function for the largest/smallest eigenvalue of $\mathrm{GOE}^N$ (i.e. $\lim_{N\to\infty} N^{-1} \log \mathbb{P}(\lambda_0^N \le -z) = -J_1(z)$ for $z \ge \sqrt{2}$, and $\lim_{N\to\infty} N^{-1} \log \mathbb{P}(\lambda_k^N \le -z) = -(k + 1) J_1(z)$ for every fixed $k \ge 0$).

## Depends on

- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md): joint eigenvalue density of $\mathrm{GOE}^N$ with Vandermonde factor $\prod_{i<j}|\lambda_i - \lambda_j|$
- [Semicircle distribution](../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/semicircle-law.md): Wigner semicircle distribution
- [Ben Arous–Guionnet large deviation principle](../../../Probability/large-deviations/ben-arous-guionnet-large-deviations/ben-arous-guionnet-ldp.md): Ben Arous–Guionnet large deviation principle for the empirical spectral measure
- [The Ben Arous–Guionnet rate function](../../../Probability/large-deviations/ben-arous-guionnet-large-deviations/ben-arous-guionnet-rate.md): logarithmic-energy rate function of the Gaussian $\beta$-ensemble

## Proof depends on

- [Ben Arous–Guionnet large deviation principle](../../../Probability/large-deviations/ben-arous-guionnet-large-deviations/ben-arous-guionnet-ldp.md): exponentially tight spectral-measure LDP governing the $k$-th eigenvalue rate $(k+1) J_1$

## Sources

- A. Auffinger, G. Ben Arous, and J. Černý, "Random Matrices and Complexity of Spin Glasses", *Communications on Pure and Applied Mathematics* 66 (2013), 165–201, Theorem 2.11, [doi:10.1002/cpa.21422](https://doi.org/10.1002/cpa.21422).
- G. Ben Arous, A. Dembo, and A. Guionnet, "Aging of spherical spin glasses", *Probability Theory and Related Fields* 120 (2001), 1–67, Theorem 6.2, [doi:10.1007/PL00008774](https://doi.org/10.1007/PL00008774).
