# Rigidity for the local edge log-gas

Under the confined local measure $\sigma_{\mathbf{y}}$ with a good boundary condition $\mathbf{y} \in \mathcal{R}^*$, each of the first $K$ particles lies within $N^{-2/3+\xi} k^{-1/3}$ of its classical location, with a Gaussian tail in the deviation.

Let $\beta > 0$ and $\delta > 0$, let $\xi > 0$ be a constant that is small enough depending on $\delta$, and use the notation of the local-edge-log-gas page: $V$ is a regular one-cut $C^4$ potential with the convexity bound and growth condition of the regular-one-cut-potentials page whose equilibrium density has left endpoint $A = 0$, $K$ satisfies $N^{\delta} \le K \le N^{1-\delta}$, $I = \llbracket 1, K \rrbracket$, and $\sigma_{\mathbf{y}}$ is the confined local measure with external configuration $\mathbf{y}$. Assume $\mathbf{y} \in \mathcal{R}^*_{K,V,\beta}(\xi)$. Then there are constants $C, c > 0$, independent of $\mathbf{y}$ and $K$, such that for all large enough $N$, every $k \in I$ and every $u \ge 1$,

$$
\mathbb{P}^{\sigma_{\mathbf{y}}}\Bigl(|x_k - \gamma_k| > C N^{-\frac{2}{3} + \xi} k^{-\frac{1}{3}}\, u\Bigr) \le e^{-c u^2}.
$$

## Depends on

- [Local edge log-gas with frozen outer particles and good boundary conditions](local-edge-log-gas-and-good-boundary-conditions.md)
- [Regular one-cut potentials, classical locations and the left-edge normalization](regular-one-cut-potentials-and-classical-edge-locations.md)

## Proof depends on

- [Optimal rigidity of beta-ensemble particles up to the edge](optimal-rigidity-for-beta-ensembles-up-to-the-edge.md)
- [Local edge log-gas with frozen outer particles and good boundary conditions](local-edge-log-gas-and-good-boundary-conditions.md)

## Expansion

Check whether the bound of Theorem 3.1, stated here for $u \ge 1$, also holds for $0 < u < 1$, with the same threshold $C N^{-\frac{2}{3} + \xi} k^{-\frac{1}{3}}\, u$ and the same tail $e^{-c u^2}$. The bound for $u \ge 1$ and the trivial bound by $1$ give only $e^{c} e^{-c u^2}$ for all $u > 0$, not the prefactor $1$.

## Sources

- P. Bourgade, L. Erdős, and H.-T. Yau, *Edge universality of beta ensembles*, Comm. Math. Phys. 332 (2014), no. 1, 261–353, [DOI](https://doi.org/10.1007/s00220-014-2120-z), Section 3, Theorem 3.1, and Section 6.5 (theorem numbers here and on the neighbouring pages are those of arXiv:1306.5728v2).
