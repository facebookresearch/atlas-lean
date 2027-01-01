# Locally differentially private Le Cam two-point lower bound

Combining Le Cam's two-point testing reduction with sequentially interactive KL tensorization replaces the sample size $n$ by the effective private sample size $n(e^\varepsilon - 1)^2$ against total variation squared for every sequentially interactive $\varepsilon$-LDP channel.

Let $\mathcal{P}$ be a family of distributions on $\mathcal{X}$, let $\theta : \mathcal{P} \to \Theta$ be a parameter functional into a metric space $(\Theta, \rho)$, and let $\Phi : [0, \infty) \to [0, \infty)$ be a nondecreasing loss with $\Phi(0) = 0$. Suppose $P_1, P_2 \in \mathcal{P}$ satisfy $\rho(\theta(P_1), \theta(P_2)) \ge 2\delta$ for some $\delta > 0$.

Then for every sample size $n \ge 1$ and every privacy parameter $\varepsilon > 0$, the sequentially interactive $\varepsilon$-LDP minimax risk (infimum over all $Q \in \mathcal{Q}_\varepsilon$ and estimators $\hat{\theta}$) obeys

$$
\mathfrak{M}_n\bigl(\theta(\mathcal{P}), \Phi \circ \rho; \varepsilon\bigr) \ge \frac{1}{2}\, \Phi(\delta)\left(1 - \sqrt{2 n\, (e^{\varepsilon} - 1)^2\, \|P_1 - P_2\|_{\mathrm{TV}}^2}\right)_+,
$$

where $(t)_+ = \max(t, 0)$ (and for $\varepsilon \in (0, 23/35]$, since $(e^\varepsilon - 1)^2 \le 2\varepsilon^2$, this gives Duchi, Jordan, and Wainwright's Proposition 1 bound $\frac{1}{2}\Phi(\delta)(1 - \sqrt{4 n \varepsilon^2 \|P_1 - P_2\|_{\mathrm{TV}}^2})_+$).

Applied to one-dimensional mean estimation over distributions with $\mathbb{E}_P[X] \in [-1, 1]$ and $\mathbb{E}_P[|X|^k] \le 1$ ($k > 1$) under squared error loss for $\varepsilon \in (0, 1]$, this yields the locally private minimax rate $\Theta(\min\{1, (n\varepsilon^2)^{-(k-1)/k}\})$ (Corollary 1 of Duchi, Jordan, and Wainwright 2018).

## Depends on

- [Sequentially interactive locally differentially private channels](sequential-ldp-channel.md)
- [Locally private minimax risk](locally-private-minimax-risk.md)
- [Duchi–Jordan–Wainwright KL contraction bound under local differential privacy](private-kl-contraction-bound.md)
- [Le Cam's two-point bound](../lecam-two-point.md)
- [Le Cam's two-point bound with Pinsker's inequality](../mul-one-sub-sqrt-kl-div-le-minimax.md)

## Proof depends on

- [Law of the private transcript](private-transcript-law.md)
- [Duchi–Jordan–Wainwright KL contraction bound under local differential privacy](private-kl-contraction-bound.md)
- [Le Cam's two-point bound](../lecam-two-point.md)
- [Le Cam's two-point bound with Pinsker's inequality](../mul-one-sub-sqrt-kl-div-le-minimax.md)
- [Tensorization of KL divergence and product Pinsker bounds](../../../../InformationTheory/information-inequalities/kl-tensorization-and-product-conditioning/kl-tensorization-for-products.md)

## Sources

- J. C. Duchi, M. I. Jordan, and M. J. Wainwright, *Minimax optimal procedures for locally private estimation*, Journal of the American Statistical Association 113 (2018), 182–201, [DOI:10.1080/01621459.2017.1389735](https://doi.org/10.1080/01621459.2017.1389735), Section 3.1 (Proposition 1), Section 3.2 (Corollary 1), and Section 3.3 (Corollary 3).
