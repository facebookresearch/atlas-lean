# Level repulsion for the local edge log-gas

Under the confined local measure $\sigma_{\mathbf{y}}$ with a good boundary condition $\mathbf{y} \in \mathcal{R}$, the gap between the last internal particle $x_K$ and the first external particle $y_{K+1}$ is at most $s K^{-1/3} N^{-2/3}$ with probability at most a multiple of $s^{\beta+1}$, with the losses in $K$ and $N$ given below.

Let $\beta > 0$ and $\delta > 0$, let $\xi > 0$ be a constant that is small enough depending on $\delta$, and use the notation of the local-edge-log-gas page: $V$ is a regular one-cut $C^4$ potential with the convexity bound and growth condition of the regular-one-cut-potentials page whose equilibrium density has left endpoint $A = 0$, $K$ satisfies $N^{\delta} \le K \le N^{1-\delta}$, and $\sigma_{\mathbf{y}}$ is the confined local measure with external configuration $\mathbf{y}$. Then there are constants $C, c > 0$ such that for every $\mathbf{y} \in \mathcal{R} = \mathcal{R}_{K,V,\beta}(\xi)$ and every $s > 0$,

$$
\mathbb{P}^{\sigma_{\mathbf{y}}}\bigl[y_{K+1} - x_K \le s K^{-1/3} N^{-2/3}\bigr] \le C \bigl(K^2 s\bigr)^{\beta + 1},
$$

$$
\mathbb{P}^{\sigma_{\mathbf{y}}}\bigl[y_{K+1} - x_K \le s K^{-1/3} N^{-2/3}\bigr] \le C \bigl(N^{C\xi} s\bigr)^{\beta + 1} + e^{-N^{c}}.
$$

## Depends on

- [Local edge log-gas with frozen outer particles and good boundary conditions](local-edge-log-gas-and-good-boundary-conditions.md)
- [Regular one-cut potentials, classical locations and the left-edge normalization](regular-one-cut-potentials-and-classical-edge-locations.md)

## Proof depends on

- [Local edge log-gas with frozen outer particles and good boundary conditions](local-edge-log-gas-and-good-boundary-conditions.md)

## Sources

- P. Bourgade, L. Erdős, and H.-T. Yau, *Edge universality of beta ensembles*, Comm. Math. Phys. 332 (2014), no. 1, 261–353, [DOI](https://doi.org/10.1007/s00220-014-2120-z), Section 3, Theorem 3.2, and Appendix D (theorem numbers here and on the neighbouring pages are those of arXiv:1306.5728v2).
