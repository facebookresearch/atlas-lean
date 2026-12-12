# Partial coherence from the inverse spectral density matrix

For a multichannel stationary process with positive-definite spectral matrix $S(\omega)$, the partial coherence between channels $i$ and $j$ controlling for all other channels at all lags equals the negated normalized $(i, j)$ entry of the inverse spectral matrix $S(\omega)^{-1}$.

**Theorem (Brillinger 2001; Dahlhaus 2000).** Let $\{X_t\}_{t \in \mathbb{Z}}$ be a $d$-channel ($d \ge 3$) zero-mean weakly stationary time series whose cross-spectral density matrix $S(\omega)$ is Hermitian positive definite at every $\omega \in [-\pi, \pi]$, and let $P(\omega) = S(\omega)^{-1}$ be its inverse spectral matrix (which for a stable $\mathrm{MVAR}(p)$ process equals $P(\omega) = A(\omega)^H \Sigma^{-1} A(\omega)$). For distinct channels $i \ne j$, let $K = \{1, \dots, d\} \setminus \{i, j\}$ and let $S_{\{i,j\}|K}(\omega) = S_{\{i,j\},\{i,j\}}(\omega) - S_{\{i,j\},K}(\omega) S_{KK}(\omega)^{-1} S_{K,\{i,j\}}(\omega)$ be the residual $2 \times 2$ cross-spectral matrix of $(X_i, X_j)$ after optimal linear two-sided Wiener filtering out all channels in $K$. Then the **partial coherency** $\Pi_{ij}(\omega) = (S_{\{i,j\}|K})_{12}(\omega) / \sqrt{(S_{\{i,j\}|K})_{11}(\omega)(S_{\{i,j\}|K})_{22}(\omega)}$ satisfies

$$
\Pi_{ij}(\omega) = -\frac{P_{ij}(\omega)}{\sqrt{P_{ii}(\omega)\,P_{jj}(\omega)}} \qquad (\omega \in [-\pi, \pi]),
$$

and $\Pi_{ij}(\omega) = 0$ for all $\omega \in [-\pi, \pi]$ if and only if the residual series $\tilde{X}_i$ and $\tilde{X}_j$ are uncorrelated at all lags (conditional non-interaction in the partial-correlation graph).

**Proof sketch.** Permuting indices so $\{i, j\}$ is the leading $2 \times 2$ block, block-matrix inversion identifies the leading $2 \times 2$ block of $P(\omega) = S(\omega)^{-1}$ as $P_{\{i,j\},\{i,j\}}(\omega) = S_{\{i,j\}|K}(\omega)^{-1}$. Inverting a $2 \times 2$ Hermitian positive-definite matrix negates the off-diagonal entry and swaps the two positive diagonal entries up to the common positive factor $(\det S_{\{i,j\}|K})^{-1}$, which cancels upon dividing by $\sqrt{P_{ii}(\omega) P_{jj}(\omega)}$.

## Depends on

- [MVAR transfer matrix and spectral density factorization](mvar-transfer-and-spectral-factorization-identity.md)

## Proof depends on

- [MVAR transfer matrix and spectral density factorization](mvar-transfer-and-spectral-factorization-identity.md)

## Sources

- R. Dahlhaus, "Graphical interaction models for multivariate time series", *Metrika* 51(2) (2000), 157–172, Theorem 2.4, [doi:10.1007/s001840000055](https://doi.org/10.1007/s001840000055).
- D. R. Brillinger, *Time Series: Data Analysis and Theory*, Classics in Applied Mathematics 36, SIAM, 2001, Section 8.3, [doi:10.1137/1.9780898719246](https://doi.org/10.1137/1.9780898719246).
- M. Eichler, "Graphical modelling of multivariate time series", *Probability Theory and Related Fields* 153 (2012), 233–268, [doi:10.1007/s00440-011-0345-8](https://doi.org/10.1007/s00440-011-0345-8).
