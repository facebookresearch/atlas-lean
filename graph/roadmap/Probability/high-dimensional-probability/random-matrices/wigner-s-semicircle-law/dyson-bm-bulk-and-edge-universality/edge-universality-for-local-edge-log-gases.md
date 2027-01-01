# Edge universality for local edge log-gases

For $\beta \ge 1$, two regular one-cut $C^4$ potentials normalized at the left edge and good boundary conditions for each, the expectations under the two confined local measures of a fixed smooth compactly supported function of a fixed number of the first $K^\zeta$ particles, after edge rescaling, agree up to $N^{-\chi}$.

Let $\beta \ge 1$, let $V$ and $\widetilde{V}$ be regular one-cut $C^4$ potentials, each normalized at the left edge (so that $A = \widetilde{A} = 0$) and each with the convexity bound and growth condition of the regular-one-cut-potentials page, and write $\rho = \rho_V$, $\widetilde{\rho} = \rho_{\widetilde{V}}$. Use the notation of the local-edge-log-gas page, with a tilde for every object belonging to $\widetilde{V}$. Fix small constants $\xi, \delta > 0$ and a constant $0 < \zeta < 1$ with

$$
C_0\, \xi < \delta (1 - \zeta)
$$

for a sufficiently large universal constant $C_0$, and let $K$ satisfy $N^{\delta} \le K \le N^{2/5 - \delta}$. For an external configuration $\mathbf{y}$ let $\alpha_j = \alpha_j(\mathbf{y})$, $j \in \llbracket 1, K \rrbracket$, be defined by

$$
\int_0^{\alpha_j} \rho(s)\, ds = \frac{j}{K + 1} \int_0^{y_+} \rho(s)\, ds,
$$

and let $\widetilde{\alpha}_j$ be defined in the same way from $\widetilde{\rho}$ and $\widetilde{\mathbf{y}}$. Then there is a small constant $\chi > 0$, independent of $N$ and $K$, with the following property. Let $\mathbf{y} \in \mathcal{R}^\#_{K,V,\beta}(\xi) \cap \mathcal{R}^*_{K,V,\beta}(\xi)$ and $\widetilde{\mathbf{y}} \in \mathcal{R}^\#_{K,\widetilde{V},\beta}(\xi) \cap \mathcal{R}^*_{K,\widetilde{V},\beta}(\xi)$, let $m \in \mathbb{N}$ be fixed, let $\Lambda \subset \llbracket 1, K^{\zeta} \rrbracket$ with $|\Lambda| = m$, and let $O : \mathbb{R}^m \to \mathbb{R}$ be smooth and compactly supported. Then for all large enough $N$,

$$
\left|\mathbb{E}^{\sigma_{\mathbf{y}}} O\Bigl(\bigl(N^{2/3} j^{1/3} (x_j - \alpha_j)\bigr)_{j \in \Lambda}\Bigr) - \mathbb{E}^{\widetilde{\sigma}_{\widetilde{\mathbf{y}}}} O\Bigl(\bigl(N^{2/3} j^{1/3} (x_j - \widetilde{\alpha}_j)\bigr)_{j \in \Lambda}\Bigr)\right| \le N^{-\chi}.
$$

## Depends on

- [Local edge log-gas with frozen outer particles and good boundary conditions](local-edge-log-gas-and-good-boundary-conditions.md)
- [Regular one-cut potentials, classical locations and the left-edge normalization](regular-one-cut-potentials-and-classical-edge-locations.md)

## Proof depends on

- [Optimal rigidity of beta-ensemble particles up to the edge](optimal-rigidity-for-beta-ensembles-up-to-the-edge.md)
- [Rigidity for the local edge log-gas](rigidity-for-local-edge-log-gases.md)
- [Level repulsion for the local edge log-gas](level-repulsion-for-local-edge-log-gases.md)
- [Local edge log-gas with frozen outer particles and good boundary conditions](local-edge-log-gas-and-good-boundary-conditions.md)
- [Dyson Brownian motion stochastic differential equation](../spectral-laws-and-dyson-bm/dyson-brownian-motion-sde.md)
- [Strong well-posedness and non-collision of Dyson Brownian motion](../spectral-laws-and-dyson-bm/dyson-non-collision-and-matrix-brownian-motion.md)

## Sources

- P. Bourgade, L. Erdős, and H.-T. Yau, *Edge universality of beta ensembles*, Comm. Math. Phys. 332 (2014), no. 1, 261–353, [DOI](https://doi.org/10.1007/s00220-014-2120-z), Section 3, equation (3.10) and Theorem 3.3, and Sections 7–10 (theorem numbers here and on the neighbouring pages are those of arXiv:1306.5728v2).
