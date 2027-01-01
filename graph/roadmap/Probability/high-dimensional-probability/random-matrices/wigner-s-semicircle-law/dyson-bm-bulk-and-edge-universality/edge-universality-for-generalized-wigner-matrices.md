# Edge universality for generalized Wigner matrices

For a generalized Wigner matrix with uniformly subexponentially decaying entries, the expectation of a fixed smooth compactly supported function of a fixed number of the rescaled edge eigenvalues $N^{2/3} j^{1/3} (\lambda_j - \gamma_j)$, $j \le N^{\kappa}$ with $\kappa < 1/4$, agrees up to $O(N^{-\chi})$ with its value for the Gaussian ensemble of the same symmetry class.

Let $H = (h_{ij})_{i,j=1}^N$ be a generalized Wigner matrix with uniformly subexponentially decaying entries: a real symmetric ($\beta = 1$) or complex Hermitian ($\beta = 2$) matrix with independent entries $h_{ij} = \overline{h_{ji}}$, $i \le j$, of mean $0$ and variance $\sigma_{ij}^2 = \mathbb{E}|h_{ij}|^2 > 0$ (the laws and variances may depend on $N$), such that $\mathbb{P}(|h_{ij}| > x \sigma_{ij}) \le \vartheta^{-1} \exp(-x^{\vartheta})$ for all $x > 0$ with a constant $\vartheta > 0$ independent of $N, i, j$, such that $\sum_{i=1}^N \sigma_{ij}^2 = 1$ for every $j$ and $C_1/N \le \sigma_{ij}^2 \le C_2/N$ for constants $C_1, C_2 > 0$ independent of $N$, and, when $\beta = 2$, such that for $i < j$ the covariance matrix of $(\operatorname{Re} h_{ij}, \operatorname{Im} h_{ij})$ is at least $C_1/N$ in the sense of matrices (the diagonal entries are real). Let $\lambda_1 \le \dots \le \lambda_N$ be its ordered eigenvalues, let $\gamma_j$ be defined by $\int_{-\infty}^{\gamma_j} \rho_{\mathrm{sc}}(s)\, ds = j/N$ for the semicircle density $\rho_{\mathrm{sc}}(s) = \frac{1}{2\pi}\sqrt{(4 - s^2)_+}$, and let $\mu_{\mathrm{G}}$ be the standard Gaussian ensemble of the symmetry class of $H$, the $\beta$-ensemble with potential $V(x) = \frac{1}{2} x^2$ and $\beta = 1$ (GOE) or $\beta = 2$ (GUE).

Then for any $\kappa < 1/4$ there exists $\chi > 0$ such that the following holds. For every fixed $m \ge 1$ and every smooth compactly supported $O : \mathbb{R}^m \to \mathbb{R}$ there is a constant $C > 0$ such that for every $N$ and every $\Lambda \subset \llbracket 1, N^{\kappa} \rrbracket$ with $|\Lambda| = m$,

$$
\left|\bigl(\mathbb{E}^{H} - \mathbb{E}^{\mu_{\mathrm{G}}}\bigr)\, O\Bigl(\bigl(N^{2/3} j^{1/3} (\lambda_j - \gamma_j)\bigr)_{j \in \Lambda}\Bigr)\right| \le C N^{-\chi}.
$$

## Remarks

The source's claims beyond the statement above.

- The source adds that its two corollaries for $\beta$-ensembles have analogues for generalized Wigner matrices of both symmetry classes (Section 2.2, after Theorem 2.7, on Corollaries 2.2 and 2.3).

## Depends on

- [General one-dimensional beta-ensemble with confining potential](../beta-ensembles-and-coulomb-gases/general-one-dimensional-beta-ensemble.md)
- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Semicircle density](../semicircle-pdfreal.md)

## Proof depends on

- [Edge universality for Gaussian-divisible generalized Wigner matrices](edge-universality-for-gaussian-divisible-generalized-wigner-matrices.md)
- [Extreme-eigenvalue universality under two-moment matching](extreme-eigenvalue-universality-under-two-moment-matching.md)
- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](gaussian-divisible-matrix-and-ou-flow.md)

## Expansion

The source's proof (Section 5.2) compares $H$ with a Gaussian-divisible matrix $H_t$: Theorem 5.1 for $H_t$, and the extension of Theorem 5.6 to the joint law of the eigenvalues $\lambda_j$, $j \in \Lambda$. The comparison needs the first two moments of the two matrices to match, and with the linked Ornstein–Uhlenbeck flow they do not match exactly: in the real case the flow starts with variance column sums $1$, while its Gaussian matrix has column sums $1 + 1/N$, so for $t > 0$ the column sums are $1 + (1 - e^{-t})/N$. A step is still required: justify a variance-normalized Gaussian perturbation and transfer the short-flow estimate to it before applying the joint comparison. The [two-moment page](extreme-eigenvalue-universality-under-two-moment-matching.md) states Theorem 5.6 for $\lambda_N$ and $\lambda_1$ only. Erdős–Yau–Yin state the joint extension for a fixed number of extreme eigenvalues (their equation (2.42)) without the details of its proof, and the source quotes it for indices up to $N^{\varepsilon}$, while this statement uses indices up to $N^{\kappa}$. Expand by adding a page for that joint two-moment comparison, for the indices used here, from a source that settles it.

## Related regimes

The [Wigner edge limits overview](../../../../point-processes/determinantal-spectral-processes/wigner-edge-limits-by-ensemble.md) distinguishes this comparison from the sharp tail criterion for identically distributed real entries.

## Sources

- P. Bourgade, L. Erdős, and H.-T. Yau, *Edge universality of beta ensembles*, Comm. Math. Phys. 332 (2014), no. 1, 261–353, [DOI](https://doi.org/10.1007/s00220-014-2120-z), Section 2.2, Definition 2.6 and Theorem 2.7, and Section 5 (theorem numbers here and on the neighbouring pages are those of arXiv:1306.5728v2).
