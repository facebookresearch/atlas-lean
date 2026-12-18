# CGMT transfer for the error of a regularized M-estimator

If the auxiliary optimization of a regularized M-estimator separates, with high probability, its value from its value restricted away from an error radius $\alpha_*$, then the norm of the estimator's error vector concentrates at $\alpha_*$.

Work in the setting of [regularized M-estimation in the proportional regime](regularized-m-estimation-proportional-regime.md), with the error vector $\hat{w} = (\hat{x} - x_0)/\sqrt{n}$, a minimizer of the error problem $M$, and the auxiliary optimization values $\phi(g, h)$ and $\phi_{\mathcal{S}^c}(g, h)$ of [the primary and auxiliary optimizations of the M-estimator](m-estimator-primary-and-auxiliary-optimizations.md), which depend on the constants $K_\alpha$ and $K_\beta$. Suppose Assumptions 1 and 2 hold and the scalar performance optimization problem has a unique minimizer $\alpha_*$ in the variable $\alpha$, as in the Master Theorem.

**Lemma (CGMT for the M-estimator; Thrampoulidis, Lemma B.1.3).** For $\varepsilon > 0$, let $\mathcal{S} := \{w \in \mathbb{R}^n : |\|w\|_2 - \alpha_*| < \varepsilon\}$. Suppose that for every $K_\alpha > \alpha_*$ and every sufficiently large $K_\beta$ there are constants $\bar{\phi} < \bar{\phi}_{\mathcal{S}^c}$ such that, for all $\eta > 0$, with probability tending to $1$ as $n \to \infty$,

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

## Expansion

The source's proof (Appendix B.2, pp. 197–198) needs two pieces that no page states yet:

- the max–min form of the convex–concave upper-tail comparison, $\mathbb{P}(\Phi > c) \le 2\,\mathbb{P}(\phi^D \ge c)$, where $\phi^D$ is the auxiliary problem with its maximization outside its minimization; the thesis cites it from Thrampoulidis–Oymak–Hassibi (COLT 2015, eq. (32), p. 22) in footnote 2 (p. 198). The CGMT page states only the min–max form, and the auxiliary value $\phi(g, h)$ here sits between the two orders of optimization;
- its application to the primary optimization, whose $\psi$ is defined through an inner optimum over the unbounded variables $v$ and $s$ and can take the value $-\infty$, which the CGMT page's hypothesis of a continuous $\psi$ on compact sets does not cover.

Given those, the source's argument runs as follows. By the bounding lemma it suffices to show that a minimizer $w_*$ of the bounded primary optimization lies in $\mathcal{S}$ with probability tending to one, that is, that the primary optimization's value $\Phi_{\mathcal{S}^c}$ with $w$ restricted to $w \notin \mathcal{S}$ exceeds its value $\Phi$. The min-max inequality compares the auxiliary problem in the CGMT's order of optimization, and its dual, with $\phi_{\mathcal{S}^c}(g, h)$ and $\phi(g, h)$. With $\eta := (\bar{\phi}_{\mathcal{S}^c} - \bar{\phi})/3$, the two tail comparisons and hypotheses (a) and (b) give, with probability tending to one, $\Phi_{\mathcal{S}^c} \ge \bar{\phi}_{\mathcal{S}^c} - \eta > \bar{\phi} + \eta \ge \Phi$.

## Sources

- C. Thrampoulidis, *Recovering Structured Signals in High Dimensions via Non-Smooth Convex Optimization: Precise Performance Analysis*, Ph.D. thesis, California Institute of Technology, 2016 (defended May 17, 2016), [doi:10.7907/Z998850V](https://doi.org/10.7907/Z998850V), <https://thesis.caltech.edu/9836/07/main.pdf>: Appendix B.1, Lemma B.1.3 (pp. 192–193), and its proof in Appendix B.2, eqs. (B.17)–(B.23) (pp. 197–198). The thesis writes "Let α_* be as defined in Theorem 4.2.1" (p. 192); this page states that as Assumptions 1 and 2 and the uniqueness of α_*, and the proof uses Lemma B.1.2, which needs Assumption 4.2.1(b) (p. 197).
- C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized $M$-estimators in High-dimensions", [arXiv:1601.06233v1](https://arxiv.org/abs/1601.06233v1) (January 2016), cited in the thesis as [TAH16]: the same lemma as Lemma A.3 (p. 41), with its proof in §B.5 (pp. 44–45). A revised version appeared in *IEEE Transactions on Information Theory* 64 (2018), 5592–5628, [doi:10.1109/TIT.2018.2840720](https://doi.org/10.1109/TIT.2018.2840720); it was not read, and nothing here rests on it.
