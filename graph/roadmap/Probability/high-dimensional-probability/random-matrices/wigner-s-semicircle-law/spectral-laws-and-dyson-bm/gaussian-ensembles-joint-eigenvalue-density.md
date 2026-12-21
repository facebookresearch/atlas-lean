# Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles

The ordered eigenvalues $\lambda_1 \le \dots \le \lambda_N$ of an $N \times N$ GOE ($\beta = 1$) or GUE ($\beta = 2$) matrix have joint Vandermonde–Gaussian density on the Weyl chamber $\lambda_1 < \dots < \lambda_N$.

Fix $N \ge 1$ and $\beta \in \{1, 2\}$. Let $H_N$ be a normalized $N \times N$ Gaussian Orthogonal Ensemble (GOE, $\beta = 1$, real symmetric with independent entries $H_{ii} \sim \mathcal{N}(0, 2/N)$ and $H_{ij} \sim \mathcal{N}(0, 1/N)$ for $i < j$) or Gaussian Unitary Ensemble (GUE, $\beta = 2$, complex Hermitian with $H_{ii} \sim \mathcal{N}(0, 1/N)$ and independent $\operatorname{Re} H_{ij}, \operatorname{Im} H_{ij}$ of law $\mathcal{N}(0, 1/(2N))$ for $i < j$). Then almost surely the eigenvalues of $H_N$ are distinct, and the ordered eigenvalues have joint density on the Weyl chamber $\Delta_N$ ($\lambda_1 < \dots < \lambda_N$):

$$
p_{N,\beta}(\lambda_1, \dots, \lambda_N) = \frac{1}{Z_{N,\beta}} \prod_{1 \le i < j \le N} (\lambda_j - \lambda_i)^\beta \exp\left(-\frac{\beta N}{4} \sum_{i=1}^N \lambda_i^2\right),
$$

with normalizing constant $Z_{N,\beta} > 0$ evaluated explicitly by Selberg's integral.

## Expansion

Statement prerequisites:

- [Normalised real Wigner matrix](../wigner-matrix-real.md)
- [The Gaussian β-ensemble](../../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md)

Proof prerequisites:

- [Normalised real Wigner matrix](../wigner-matrix-real.md)
- [The Gaussian β-ensemble](../../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md)

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 2, Section 2.5, Theorem 2.5.2 (rescaled by $N^{-1/2}$ from the unnormalized ensemble).
- T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132, American Mathematical Society (2012), [AMS](https://doi.org/10.1090/gsm/132), Chapter 2, Section 2.6, Proposition 2.6.2.
