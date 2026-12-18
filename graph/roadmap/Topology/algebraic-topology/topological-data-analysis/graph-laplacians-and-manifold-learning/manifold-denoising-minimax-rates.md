# Minimax rates for first-order graph-Laplacian smoothing over Sobolev spaces

For noisy observations of a function in the first-order Sobolev ball $H^1$ on an intrinsic $m$-dimensional domain ($m \in \{1, 2, 3\}$) or compact manifold, tuned first-order graph-Laplacian smoothing achieves the minimax-optimal squared $L^2$ error rate $O(n^{-2/(2 + m)})$, adapting to the intrinsic dimension $m$.

Let $\mathcal{X} \subset \mathbb{R}^D$ be a compact $m$-dimensional smooth domain (or embedded compact Riemannian submanifold of intrinsic dimension $m \in \{1, 2, 3\}$ where the first-order Sobolev space $H^1$ embeds into $L^2$ with spectral-decay exponent $2/m > 1/2$), let $X_1, \dots, X_n$ be i.i.d. samples from a bounded strictly positive density $p$, and suppose $y_i = f^*(X_i) + \xi_i$ ($i = 1, \dots, n$) with independent mean-zero sub-Gaussian noise $\xi_i$ of variance $\sigma^2 > 0$ and true signal $f^* \in H^1(\mathcal{X})$ satisfying $\|f^*\|_{H^1(\mathcal{X})} \le R$. Let $\hat{f}_{\tau_n, 1}$ be the first-order [Laplacian-regularized denoising estimator](laplacian-regularized-manifold-denoising.md) ($s = 1$) on the $\varepsilon_n$-neighborhood graph with properly tuned bandwidth $\varepsilon_n$ and regularization parameter $\tau_n$. Then with high probability,

$$\frac{1}{n} \sum_{i=1}^n \bigl(\hat{f}_{\tau_n, 1}(X_i) - f^*(X_i)\bigr)^2 \le C(\mathcal{X}, p, R, \sigma)\, n^{-\frac{2}{2 + m}}$$

(up to logarithmic factors depending on the bandwidth regime), matching the minimax-optimal nonparametric regression rate over $H^1(\mathcal{X})$ in intrinsic dimension $m$. Higher-order smoothness classes $H^s$ ($s \ge 2$) are discussed as an extension using higher-order iterated graph-Laplacian penalties $L^s$ (Green–Balakrishnan–Tibshirani 2021, §5).

## Depends on

- [Laplacian-regularized manifold denoising and semi-supervised estimator](laplacian-regularized-manifold-denoising.md)
- [Unnormalized, random-walk, and symmetric normalized geometric graph Laplacians](geometric-graph-laplacians.md)
- [Continuum limit and label-rate / Sobolev thresholds of Laplacian semi-supervised learning](semi-supervised-laplacian-continuum-limit.md)

## Proof depends on

- [Two-regime eigenvalue bounds for neighborhood graph denoising](spectral-rates-on-sampled-manifolds/two-regime-weyl-bound-for-neighborhood-graphs.md), for the unnormalized graph under the domain or manifold sampling hypotheses of Lemma 2 or (A.50), respectively.
- [Continuum limit and label-rate / Sobolev thresholds of Laplacian semi-supervised learning](semi-supervised-laplacian-continuum-limit.md)

## Expansion

To break this frontier statistical-rates umbrella down into formalizable leaves:
1. Convert the two-regime bound for $D_W-W$ to the geometric graph normalization by dividing by $n\varepsilon_n^{m+2}$. Separate the constant mode, the modes below the cutoff of order $\varepsilon_n^{-m}$ and the high-frequency part of the variance sum. Check the sampling and kernel hypotheses for the chosen graph.
2. Empirical Sobolev seminorm comparison $\frac{1}{n}\langle f^*, L_{n,\varepsilon_n} f^*\rangle \le C \|f^*\|_{H^1}^2$ with high probability for $f^* \in H^1$.
3. Bias–variance decomposition of the ridge spectral filter $(I + n\tau L)^{-1} y$ in the discrete eigenbasis, balancing bias $\tau \langle f^*, L f^*\rangle$ against variance $\frac{\sigma^2}{n} \sum_{k=0}^{n-1} (1 + n\tau \lambda_k^{(n)})^{-2} \asymp \sigma^2 n^{-1} \tau^{-m/2}$ at $\tau_n \asymp n^{-2/(2+m)}$.
4. Minimax lower bound over $H^1$ via local bump packings and Fano's inequality matching $n^{-2/(2+m)}$, plus extension to higher-order iterated graph Laplacians $L^s$ for $H^s$ balls.

## Sources

- A. Green, S. Balakrishnan, and R. J. Tibshirani, [Minimax optimal regression over Sobolev spaces via Laplacian regularization on neighborhood graphs](https://proceedings.mlr.press/v130/green21a.html), *Proceedings of the 24th International Conference on Artificial Intelligence and Statistics (AISTATS 2021)*, PMLR 130, 2021, 2602–2610, Theorems 1 and 2.
