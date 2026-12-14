# CGMT transfer for the error of a regularized M-estimator

If the auxiliary optimization of a regularized M-estimator separates, with high probability, its value from its value restricted away from an error radius $\alpha_*$, then the norm of the estimator's error vector concentrates at $\alpha_*$.

Work in the setting of [regularized M-estimation in the proportional regime](regularized-m-estimation-proportional-regime.md), with the error vector $\hat{w} = (\hat{x} - x_0)/\sqrt{n}$, a minimizer of the error problem $M$, and the auxiliary optimization values $\phi(g, h)$ and $\phi_{\mathcal{S}^c}(g, h)$ of [the primary and auxiliary optimizations of the M-estimator](m-estimator-primary-and-auxiliary-optimizations.md), which depend on the constants $K_\alpha$ and $K_\beta$. Suppose Assumptions 1 and 2 hold and the scalar performance optimization problem has a unique minimizer $\alpha_*$ in the variable $\alpha$, as in the Master Theorem.

**Lemma (CGMT for the M-estimator; Thrampoulidis–Abbasi–Hassibi, Lemma A.3).** For $\varepsilon > 0$, let $\mathcal{S} := \{w \in \mathbb{R}^n : |\|w\|_2 - \alpha_*| < \varepsilon\}$. Suppose that for every $K_\alpha > \alpha_*$ and every sufficiently large $K_\beta$ there are constants $\bar{\phi} < \bar{\phi}_{\mathcal{S}^c}$ such that, for all $\eta > 0$, with probability tending to $1$ as $n \to \infty$,

- (a) $\phi(g, h) < \bar{\phi} + \eta$, and
- (b) $\phi_{\mathcal{S}^c}(g, h) > \bar{\phi}_{\mathcal{S}^c} - \eta$.

Then

$$
\lim_{n \to \infty} \mathbb{P}\bigl(|\|\hat{w}\|_2 - \alpha_*| < \varepsilon\bigr) = 1.
$$

## Depends on

- [Regularized M-estimation in the proportional regime](regularized-m-estimation-proportional-regime.md): the model, Assumptions 1 and 2 and the scalar performance optimization problem
- [Primary and auxiliary optimizations for a regularized M-estimator](m-estimator-primary-and-auxiliary-optimizations.md): $\hat{w}$, $M$, $\phi(g, h)$ and $\phi_{\mathcal{S}^c}(g, h)$

## Proof depends on

- [Bounding the primary optimization of a regularized M-estimator](m-estimator-bounded-primary-optimization.md): reduction of the error problem to the bounded primary optimization
- [Convex Gaussian Min-Max Theorem (CGMT)](convex-gaussian-min-max-theorem.md): the lower-tail and convex–concave upper-tail comparisons of the primary and auxiliary optimizations

## Proof sketch

By the bounding lemma it suffices to show that a minimizer $w_*$ of the bounded primary optimization lies in $\mathcal{S}$ with probability tending to one, that is, that the primary optimization's value $\Phi_{\mathcal{S}^c}$ with $w$ restricted to $w \notin \mathcal{S}$ exceeds its value $\Phi$. The min-max inequality compares the auxiliary problem in the CGMT's order of optimization, and its dual, with $\phi_{\mathcal{S}^c}(g, h)$ and $\phi(g, h)$. With $\eta := (\bar{\phi}_{\mathcal{S}^c} - \bar{\phi})/3$, the two tail comparisons of the CGMT and hypotheses (a) and (b) give, with probability tending to one, $\Phi_{\mathcal{S}^c} \ge \bar{\phi}_{\mathcal{S}^c} - \eta > \bar{\phi} + \eta \ge \Phi$.

## Sources

- C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized $M$-Estimators in High Dimensions", *IEEE Transactions on Information Theory* 64 (2018), 5592–5628, [doi:10.1109/TIT.2018.2840720](https://doi.org/10.1109/TIT.2018.2840720). Read in the arXiv version, [arXiv:1601.06233v1](https://arxiv.org/abs/1601.06233v1) (January 2016), §A.2.4, Lemma A.3 (p. 41), and the proof in §B.5 (pp. 44–45); the wording and numbering of the published version were not checked.
