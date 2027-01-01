# Edge universality for Gaussian-divisible generalized Wigner matrices

Under the matrix Ornstein–Uhlenbeck flow started from a generalized Wigner matrix, the expectation of a fixed smooth compactly supported function of a fixed number of rescaled edge eigenvalues at times $t \ge N^{-\mathfrak{b}}$ agrees, up to $O(N^{-\chi})$, with its value for the Gaussian ensemble.

Let $H_0$ be a generalized Wigner matrix with uniformly subexponentially decaying entries: an $N \times N$ real symmetric ($\beta = 1$) or complex Hermitian ($\beta = 2$) matrix with independent entries $h_{ij} = \overline{h_{ji}}$, $i \le j$, of mean $0$ and variance $\sigma_{ij}^2 = \mathbb{E}|h_{ij}|^2 > 0$, such that $\mathbb{P}(|h_{ij}| > x \sigma_{ij}) \le \vartheta^{-1} \exp(-x^{\vartheta})$ for all $x > 0$ with a constant $\vartheta > 0$ independent of $N, i, j$, such that $\sum_{i=1}^N \sigma_{ij}^2 = 1$ for every $j$ and $C_1/N \le \sigma_{ij}^2 \le C_2/N$ for constants $C_1, C_2 > 0$ independent of $N$, and, when $\beta = 2$, such that for $i < j$ the covariance matrix of $(\operatorname{Re} h_{ij}, \operatorname{Im} h_{ij})$ is at least $C_1/N$ in the sense of matrices (the diagonal entries are real). Let $(H_t)_{t \ge 0}$ be the matrix Ornstein–Uhlenbeck flow started from $H_0$: the rescaled entries $v_{ij} = N^{1/2} h_{ij}(t)$ satisfy $dv_{ij} = d\mathrm{B}_{ij} - \frac{1}{2} v_{ij}\, dt$ for $i \le j$, where the Brownian motions $\mathrm{B}_{ij}$ are mutually independent and independent of $H_0$. For $i < j$ they have variance rate one: they are real when $\beta = 1$, and when $\beta = 2$ they are complex with independent real and imaginary parts of rate $1/2$. The diagonal ones $\mathrm{B}_{ii}$ are real of variance rate $2/\beta$, so that the Gaussian $\beta$-ensemble is stationary. Let $\lambda_1 \le \dots \le \lambda_N$ be the eigenvalues of $H_t + 2$, and for $t > 0$ write $f_t \mu$ for their law, where $\mu$ is the Gaussian $\beta$-ensemble with potential $V(x) = \frac{1}{2}(x - 2)^2$ and the same $\beta$ (so that the left edge of the equilibrium density is $0$). Let $\gamma_j$ be the classical locations of $V$.

Fix an integer $m > 0$ and a constant $\kappa < 1/4$. Then there are positive constants $\mathfrak{b}$ and $\chi$ such that for every smooth compactly supported $O : \mathbb{R}^m \to \mathbb{R}$ there is a constant $C$ such that

$$
\Bigl|\mathbb{E}^{f_t \mu}\, O\Bigl(N^{2/3} p_1^{1/3} (\lambda_{p_1} - \gamma_{p_1}), \dots, N^{2/3} p_m^{1/3} (\lambda_{p_m} - \gamma_{p_m})\Bigr) - \mathbb{E}^{\mu}\, O\Bigl(N^{2/3} p_1^{1/3} (\lambda_{p_1} - \gamma_{p_1}), \dots, N^{2/3} p_m^{1/3} (\lambda_{p_m} - \gamma_{p_m})\Bigr)\Bigr| \le C N^{-\chi}
$$

for all $N$, all $t \ge N^{-\mathfrak{b}}$ and all integers $1 \le p_1, \dots, p_m \le N^{\kappa}$.

## Depends on

- [General one-dimensional beta-ensemble with confining potential](../beta-ensembles-and-coulomb-gases/general-one-dimensional-beta-ensemble.md)
- [Regular one-cut potentials, classical locations and the left-edge normalization](regular-one-cut-potentials-and-classical-edge-locations.md)
- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](gaussian-divisible-matrix-and-ou-flow.md)

## Proof depends on

- [Optimal eigenvalue rigidity for generalized Wigner matrices](../local-laws-and-rigidity/optimal-eigenvalue-rigidity-wigner.md)
- [Erdős–Yau–Yin three-step universality strategy and local relaxation flow](local-relaxation-flow-and-three-step-universality.md)
- [Optimal rigidity of beta-ensemble particles up to the edge](optimal-rigidity-for-beta-ensembles-up-to-the-edge.md)
- [Rigidity for the local edge log-gas](rigidity-for-local-edge-log-gases.md)
- [Level repulsion for the local edge log-gas](level-repulsion-for-local-edge-log-gases.md)
- [Edge universality for local edge log-gases](edge-universality-for-local-edge-log-gases.md)

## Sources

- P. Bourgade, L. Erdős, and H.-T. Yau, *Edge universality of beta ensembles*, Comm. Math. Phys. 332 (2014), no. 1, 261–353, [DOI](https://doi.org/10.1007/s00220-014-2120-z), Section 2.2, equations (2.12), (2.13) and Definition 2.6, and Section 5.1, Theorem 5.1 (theorem numbers here and on the neighbouring pages are those of arXiv:1306.5728v2).
