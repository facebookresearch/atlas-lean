# Shifted GOE determinant as a mean eigenvalue density

The expected absolute determinant of a shifted $(N-1)\times(N-1)$ GOE matrix is exactly a scalar multiple of the mean eigenvalue density of an $N\times N$ GOE matrix.

Let $M_{N-1}\sim\operatorname{GOE}_{N-1}(N^{-1})$ and $M_N\sim\operatorname{GOE}_N(N^{-1})$, where the entries on and above the diagonal are independent centered Gaussians with

$$
\operatorname{Var}((M_n)_{ij})=\frac{1+\delta_{ij}}{2N}.
$$

Let $\rho_N$ be the density of the mean empirical spectral measure

$$
\mu_N(A):=\frac1N\sum_{i=1}^N\mathbb{P}(\lambda_i(M_N)\in A).
$$

**Lemma (Belius–Černý–Nakajima–Schmidt, 2022, Lemma 2.1).** For every $x\in\mathbb{R}$,

$$
\mathbb{E}\bigl[|\det(xI_{N-1}+M_{N-1})|\bigr]
=\sqrt{2}\,N^{-(N-2)/2}\Gamma\!\left(\frac N2\right)e^{Nx^2/2}\rho_N(x).
$$

## Depends on

- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md): GOE eigenvalue density and Vandermonde factor
- [Semicircle logarithmic potential and GOE extreme-eigenvalue rate function](goe-determinant-representation-and-semicircle-potential.md): normalized GOE and mean empirical spectral density $\rho_N$

## Proof depends on

- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md): insertion of the shift $x$ as one eigenvalue in the Vandermonde density

## Sources

- D. Belius, J. Černý, S. Nakajima, and M. A. Schmidt, "Triviality of the Geometry of Mixed $p$-Spin Spherical Hamiltonians with External Field", *Journal of Statistical Physics* 186 (2022), article 12, Lemma 2.1 and Appendix A, [doi:10.1007/s10955-021-02855-6](https://doi.org/10.1007/s10955-021-02855-6).
