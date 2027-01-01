# Local edge log-gas with frozen outer particles and good boundary conditions

Fixing all but the first $K$ particles of a $\beta$-ensemble near its left edge gives the local measures $\mu_{\mathbf{y}}$, $\sigma_{\mathbf{y}}$ and $\widehat{\sigma}_{\mathbf{y}}$, and the good outer configurations $\mathcal{R}$, $\mathcal{R}^*$ and $\mathcal{R}^\#$ are the outer configurations near the classical locations, with an added expectation and one-sided tail condition for $\mathcal{R}^*$ and an added gap condition for $\mathcal{R}^\#$.

Let $\beta > 0$, let $V$ be a regular one-cut $C^4$ potential with the convexity bound and growth condition of the regular-one-cut-potentials page whose equilibrium density has left endpoint $A = 0$, and let $\mu = \mu^{(N)}_{\beta, V}$ be its $\beta$-ensemble on the ordered simplex $\{\lambda_1 \le \dots \le \lambda_N\}$ with Hamiltonian

$$
\mathcal{H}(\boldsymbol{\lambda}) = \sum_{k=1}^N \frac{1}{2} V(\lambda_k) - \frac{1}{N} \sum_{1 \le i < j \le N} \log(\lambda_j - \lambda_i), \qquad \mu(d\boldsymbol{\lambda}) = \frac{1}{Z} e^{-\beta N \mathcal{H}(\boldsymbol{\lambda})}\, d\boldsymbol{\lambda}.
$$

Let $\xi > 0$ and $\delta > 0$ be small constants and $K = K_N$ with $N^{\delta} \le K \le N^{1 - \delta}$, where $N$ is large enough that $K \le N - 2$ and that $\beta(1 + N\alpha/2) > 1$ with $\alpha$ the constant of the growth condition (so that the weights of $\mu$ and of the local measures below are integrable: a single particle far away has a weight of order at most $|x|^{-\beta(1 + N\alpha/2)}$), and let $I := \llbracket 1, K \rrbracket$. Write $(\lambda_1, \dots, \lambda_N) = (x_1, \dots, x_K, y_{K+1}, \dots, y_N)$, call $\mathbf{x} = (x_1, \dots, x_K)$ the internal and $\mathbf{y} = (y_{K+1}, \dots, y_N)$ the external particles (both listed in increasing order), and write $y_+ := y_{K+1}$ and $J_{\mathbf{y}} := (-\infty, y_+)$.

1. **Local measures.** For a fixed external configuration $\mathbf{y}$, the *local measure* $\mu_{\mathbf{y}}$ is the conditional law of $\mathbf{x}$ given $\mathbf{y}$, namely the probability measure on increasing $\mathbf{x} \in J_{\mathbf{y}}^K$ with density proportional to $e^{-\beta N \mathcal{H}_{\mathbf{y}}(\mathbf{x})}$, where

    $$
    \mathcal{H}_{\mathbf{y}}(\mathbf{x}) := \frac{1}{2} \sum_{i \in I} V_{\mathbf{y}}(x_i) - \frac{1}{N} \sum_{\substack{i, j \in I \\ i < j}} \log|x_j - x_i|, \qquad V_{\mathbf{y}}(x) := V(x) - \frac{2}{N} \sum_{j \notin I} \log|x - y_j|.
    $$

2. **Confined local measures.** With $\Theta(u) := (u + 1)^2\, \mathbf{1}\{u < -1\}$, the *confined local measure* $\sigma_{\mathbf{y}}$ is the probability measure on the same set with density proportional to $e^{-\beta N \mathcal{H}^\sigma_{\mathbf{y}}(\mathbf{x})}$, where

    $$
    \mathcal{H}^\sigma_{\mathbf{y}}(\mathbf{x}) := \mathcal{H}_{\mathbf{y}}(\mathbf{x}) + \frac{2}{N} \sum_{i \in I} \Theta\bigl(N^{\frac{2}{3} - \xi} x_i\bigr).
    $$

    It is the conditional law, given $\mathbf{y}$, of the first $K$ particles under the confined measure $\sigma(d\boldsymbol{\lambda}) \propto e^{-2\beta \sum_{i=1}^N \Theta(N^{2/3 - \xi} \lambda_i)}\, \mu(d\boldsymbol{\lambda})$. The *less confined local measure* $\widehat{\sigma}_{\mathbf{y}}$ is the conditional law, given $\mathbf{y}$, of the first $K$ particles under $\widehat{\sigma}(d\boldsymbol{\lambda}) \propto e^{-\beta \sum_{i \in I} \Theta(N^{2/3 - \xi} \lambda_i)}\, \mu(d\boldsymbol{\lambda})$; its density is proportional to $e^{-\beta N \widehat{\mathcal{H}}_{\mathbf{y}}(\mathbf{x})}$ with $\widehat{\mathcal{H}}_{\mathbf{y}}(\mathbf{x}) = \mathcal{H}_{\mathbf{y}}(\mathbf{x}) + \frac{1}{N} \sum_{i \in I} \Theta(N^{2/3 - \xi} x_i)$.

3. **Good boundary conditions.** With $\gamma_k$ and $\hat{k}$ the classical locations and index of the regular-one-cut-potentials page, the sets of good external configurations are

    $$
    \mathcal{R} = \mathcal{R}_{K,V,\beta}(\xi) := \bigl\{\mathbf{y} : |y_k - \gamma_k| \le N^{-2/3 + \xi}\, \hat{k}^{-1/3} \text{ for all } k \notin I\bigr\},
    $$

    $$
    \mathcal{R}^* = \mathcal{R}^*_{K,V,\beta}(\xi) := \Bigl\{\mathbf{y} \in \mathcal{R}_{K,V,\beta}(\xi) : \text{for all } k \in I,\ \bigl|\mathbb{E}^{\sigma_{\mathbf{y}}} x_k - \gamma_k\bigr| \le N^{-2/3 + \xi} k^{-1/3}, \text{ and } \mathbb{P}^{\widehat{\sigma}_{\mathbf{y}}}\bigl(x_1 \ge \gamma_1 - N^{-2/3 + \xi}\bigr) \ge \tfrac{1}{2}\Bigr\},
    $$

    $$
    \mathcal{R}^\# = \mathcal{R}^\#_{K,V,\beta}(\xi) := \bigl\{\mathbf{y} \in \mathcal{R}_{K,V,\beta}(\xi/3) : |y_{K+1} - y_{K+2}| \ge N^{-2/3 - \xi} K^{-1/3}\bigr\}.
    $$

## Depends on

- [General one-dimensional beta-ensemble with confining potential](../beta-ensembles-and-coulomb-gases/general-one-dimensional-beta-ensemble.md)
- [Regular one-cut potentials, classical locations and the left-edge normalization](regular-one-cut-potentials-and-classical-edge-locations.md)

## Sources

- P. Bourgade, L. Erdős, and H.-T. Yau, *Edge universality of beta ensembles*, Comm. Math. Phys. 332 (2014), no. 1, 261–353, [DOI](https://doi.org/10.1007/s00220-014-2120-z), Section 3, equations (3.1)–(3.6) (theorem numbers here and on the neighbouring pages are those of arXiv:1306.5728v2).
