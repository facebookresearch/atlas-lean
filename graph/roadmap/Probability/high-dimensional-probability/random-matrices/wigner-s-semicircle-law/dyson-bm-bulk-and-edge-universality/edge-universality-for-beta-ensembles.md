# Edge universality for beta-ensembles

For $\beta \ge 1$ and two regular one-cut $C^4$ potentials normalized at the left edge, the expectations of a fixed continuously differentiable compactly supported function of a fixed number of the rescaled smallest eigenvalues $N^{2/3} j^{1/3} (\lambda_j - \gamma_j)$, $j \le N^\kappa$ with $\kappa < 2/5$, agree up to $O(N^{-\chi})$.

Let $\beta \ge 1$ and let $V, \widetilde{V} \in C^4(\mathbb{R})$ be regular one-cut potentials, each with the convexity bound $\inf V'' \ge -2W$ and the growth condition $V(x) > (2 + \alpha)\ln(1 + |x|)$ of the regular-one-cut-potentials page, whose equilibrium densities $\rho_V$ and $\rho_{\widetilde{V}}$ are supported on single intervals and are normalized at the left edge:

$$
\rho_V(t) = \sqrt{t}\,\bigl(1 + O(t)\bigr), \qquad \rho_{\widetilde{V}}(t) = \sqrt{t}\,\bigl(1 + O(t)\bigr), \qquad t \to 0^+.
$$

Let $\mu_V$ and $\mu_{\widetilde{V}}$ be the $\beta$-ensembles with potentials $V$ and $\widetilde{V}$ on the ordered simplex, with particles $\lambda_1 \le \dots \le \lambda_N$, and let $\gamma_j$ be the classical locations of $V$. Then for any constant $\kappa < 2/5$ there exists $\chi > 0$ such that the following holds. For every fixed $m \ge 1$ and every continuously differentiable compactly supported $O : \mathbb{R}^m \to \mathbb{R}$ there is a constant $C > 0$ such that for every $N$ and every $\Lambda \subset \llbracket 1, N^{\kappa} \rrbracket$ with $|\Lambda| = m$,

$$
\left|\bigl(\mathbb{E}^{\mu_V} - \mathbb{E}^{\mu_{\widetilde{V}}}\bigr)\, O\Bigl(\bigl(N^{2/3} j^{1/3} (\lambda_j - \gamma_j)\bigr)_{j \in \Lambda}\Bigr)\right| \le C N^{-\chi}.
$$

## Depends on

- [General one-dimensional beta-ensemble with confining potential](../beta-ensembles-and-coulomb-gases/general-one-dimensional-beta-ensemble.md)
- [Regular one-cut potentials, classical locations and the left-edge normalization](regular-one-cut-potentials-and-classical-edge-locations.md)

## Proof depends on

- [Optimal rigidity of beta-ensemble particles up to the edge](optimal-rigidity-for-beta-ensembles-up-to-the-edge.md)
- [Local edge log-gas with frozen outer particles and good boundary conditions](local-edge-log-gas-and-good-boundary-conditions.md)
- [Level repulsion for the local edge log-gas](level-repulsion-for-local-edge-log-gases.md)
- [Edge universality for local edge log-gases](edge-universality-for-local-edge-log-gases.md)

## Sources

- P. Bourgade, L. Erdős, and H.-T. Yau, *Edge universality of beta ensembles*, Comm. Math. Phys. 332 (2014), no. 1, 261–353, [DOI](https://doi.org/10.1007/s00220-014-2120-z), Section 2.1, Theorem 2.1, and Section 4 (theorem numbers here and on the neighbouring pages are those of arXiv:1306.5728v2).
