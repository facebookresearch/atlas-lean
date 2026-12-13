# Random-failure resilience and targeted hub fragility of scale-free networks

A configuration-model network with finite mean degree and infinite second moment (such as $p_k \sim c k^{-\gamma}$, $2 < \gamma \le 3$) retains a giant component under uniform random removal of any fraction $1 - \phi < 1$, whereas targeted removal of highest-degree hubs destroys it at a finite fraction $f_c < 1$.

## Statement

Let $\mathrm{CM}_n(\mathbf{d}^{(n)})$ satisfy the Molloy–Reed regularity hypotheses with limiting degree distribution $(p_k)_{k \ge 0}$ having finite positive mean $\langle k \rangle \in (0, \infty)$, $p_2 < 1$, and diverging second moment $\langle k^2 \rangle = \sum_{k=0}^\infty k^2 p_k = \infty$ (as holds for any power-law tail $p_k = \Theta(k^{-\gamma})$ with $2 < \gamma \le 3$, as in a configuration model whose limiting degree law is the Barabási–Albert preferential-attachment distribution at $\gamma = 3$).

1. (**Resilience under uniform random failure.**) For every retention probability $\phi \in (0, 1)$, the critical threshold is $\phi_c = 0$, so both $G^{\mathrm{site}}_n(\phi)$ and $G^{\mathrm{bond}}_n(\phi)$ retain a giant component of linear order $\Theta(n)$ with probability tending to $1$.
2. (**Fragility under degree-targeted attack.**) For an integer threshold $K \ge 0$, delete all vertices of degree strictly greater than $K$ (together with all incident edges), removing asymptotic vertex fraction $f(K) = \sum_{k > K} p_k$. Define the remaining-edge branching ratio

    $$
    \kappa(K) = \frac{1}{\langle k \rangle} \sum_{k=1}^{K} k(k - 1) p_k.
    $$

Note that $\kappa(0) = \kappa(1) = 0$ and $\kappa(K) \uparrow \infty$ as $K \to \infty$. Let $K_c = \max\{K \ge 1 : \kappa(K) < 1\} < \infty$. Deleting all vertices of degree strictly greater than $K_c$ destroys the giant component ($|\mathcal{C}_1| / n \xrightarrow{\mathbb{P}} 0$) while removing a strictly smaller-than-$1$ fraction $f(K_c) < 1$ whenever $\sum_{k \le K_c} p_k > 0$.

## Proof idea

Part 1 is the $\langle k^2 \rangle = \infty$ case of the configuration-model percolation threshold theorem. For Part 2, deleting every vertex of degree $> K$ leaves every surviving vertex $v$ of degree $k \le K$ with surviving degree distributed asymptotically as $\mathrm{Bin}(k, \tilde{p}_K)$, where $\tilde{p}_K = \frac{1}{\langle k \rangle}\sum_{j=1}^K j p_j \le 1$ is the probability that a half-edge attaches to a surviving vertex. By the heterogeneous degree-dependent site-percolation criterion (with $\pi_k = \mathbf{1}_{k \le K}$), a uniformly random half-edge reaches a retained degree-$k$ vertex with probability $k p_k \pi_k / \langle k \rangle$ and exposes $k - 1$ further half-edges, yielding post-attack branching ratio $R(\pi) = \kappa(K)$. Because $\kappa(K_c) < 1$, the post-attack configuration model is subcritical and satisfies $|\mathcal{C}_1| / n \xrightarrow{\mathbb{P}} 0$.

## Depends on

- [Percolation robustness threshold on configuration-model networks](cohen-havlin-percolation-robustness-threshold.md)
- [Power-law degree tail of preferential attachment](preferential-attachment-power-law-degree-tail.md)

## Proof depends on

- [Percolation robustness threshold on configuration-model networks](cohen-havlin-percolation-robustness-threshold.md)
- [Molloy–Reed giant-component criterion](molloy-reed-giant-component-criterion.md)

## Sources

- R. Cohen, K. Erez, D. ben-Avraham, and S. Havlin, ["Breakdown of the Internet under intentional attack"](https://doi.org/10.1103/PhysRevLett.86.3682), *Physical Review Letters* 86 (2001), no. 16, 3682–3685, Equations (1)–(4).
- S. Janson, ["On percolation in random graphs with given vertex degrees"](https://doi.org/10.1214/EJP.v14-603), *Electronic Journal of Probability* 14 (2009), paper no. 5, 86–118, Theorem 3.9 and Remark 4.1 (degree-dependent site percolation).
- B. Bollobás and O. Riordan, ["Robustness and vulnerability of scale-free random graphs"](https://doi.org/10.1080/15427951.2004.10129080), *Internet Mathematics* 1 (2004), no. 1, 1–35 (related work proving the corresponding contrast directly for the LCD preferential-attachment graph).
