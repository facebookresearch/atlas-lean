# Convergence of the scalarized auxiliary optimization of a regularized M-estimator

The random scalar objective of the M-estimator's auxiliary optimization converges pointwise to the scalar performance objective, and its constrained min-max values converge to those of the deterministic problem, separating the values near and away from the unique optimal error radius.

Work in the setting of [regularized M-estimation in the proportional regime](regularized-m-estimation-proportional-regime.md), with the random scalar objective $\mathcal{R}_n$, its min-max values $\phi^{(n)}_{\mathcal{A}}$ and the deterministic values $\bar{\phi}_{\mathcal{A}}$ of [the primary and auxiliary optimizations of the M-estimator](m-estimator-primary-and-auxiliary-optimizations.md), for $\mathcal{A} \subseteq [0, \infty)$ and constants $K_\alpha, K_\beta > 0$.

**Lemma (Convergence properties of the AO; Thrampoulidis–Abbasi–Hassibi, Lemma A.5).** Suppose Assumption 1(a) and Assumption 2 hold.

1. For all $(\alpha, \tau_g, \beta, \tau_h)$, $\mathcal{R}_n(\alpha, \tau_g, \beta, \tau_h) \xrightarrow{P} \mathcal{D}(\alpha, \tau_g, \beta, \tau_h)$, where $\mathcal{D}$ takes the values at $\alpha = 0$ and $\beta = 0$ used for $\bar{\phi}_{\mathcal{A}}$. This $\mathcal{D}$ is convex in $(\alpha, \tau_g)$ and concave in $(\beta, \tau_h)$.
2. Suppose $\alpha_*$ is the unique minimizer in $\bar{\phi}_{[0, \infty)}$: the unique minimizer over $\alpha \ge 0$ of $\inf_{\tau_g > 0}\sup_{\beta \ge 0,\, \tau_h > 0}\mathcal{D}(\alpha, \tau_g, \beta, \tau_h)$. For $\varepsilon > 0$, let $S_\varepsilon := \{\alpha : |\alpha - \alpha_*| < \varepsilon\}$. Then for all sufficiently large constants $K_\alpha > \alpha_*$ and $K_\beta > 0$, and for all $\eta > 0$, with probability tending to $1$ as $n \to \infty$:
    - (i) $\phi^{(n)}_{[0, K_\alpha]} < \bar{\phi}_{[0, \infty)} + \eta$;
    - (ii) $\phi^{(n)}_{[0, K_\alpha] \setminus S_\varepsilon} \ge \bar{\phi}_{[0, \infty) \setminus S_\varepsilon} - \eta$;
    - (iii) $\bar{\phi}_{[0, \infty) \setminus S_\varepsilon} > \bar{\phi}_{[0, \infty)}$.

## Depends on

- [Regularized M-estimation in the proportional regime](regularized-m-estimation-proportional-regime.md): Assumptions 1(a) and 2 and the scalar performance objective $\mathcal{D}$
- [Primary and auxiliary optimizations for a regularized M-estimator](m-estimator-primary-and-auxiliary-optimizations.md): $\mathcal{R}_n$, $\phi^{(n)}_{\mathcal{A}}$ and $\bar{\phi}_{\mathcal{A}}$

## Proof depends on

- [Scalarization of the auxiliary optimization of a regularized M-estimator](m-estimator-auxiliary-scalarization.md): convexity and concavity of $\mathcal{R}_n$
- [L² weak law of large numbers](../../../Probability/laws-of-large-numbers/l2-weak-law-of-large-numbers/l2-weak-law.md): $\|h\|_2^2/n \to 1$ in probability

## Proof sketch

Pointwise convergence follows from Assumption 1(a) and $\|h\|_2^2/n \to 1$ by the weak law of large numbers, and convexity and concavity pass to the pointwise limit. Convexity turns the pointwise convergence into uniform convergence on compact sets, and Assumption 2 makes $\mathcal{D}$ level-bounded, so the optimizers stay in bounded sets. The minimizers of the random problems over $\alpha$ then concentrate near the unique minimizer $\alpha_*$ of the deterministic one.

## Sources

- C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized $M$-Estimators in High Dimensions", *IEEE Transactions on Information Theory* 64 (2018), 5592–5628, [doi:10.1109/TIT.2018.2840720](https://doi.org/10.1109/TIT.2018.2840720). Read in the arXiv version, [arXiv:1601.06233v1](https://arxiv.org/abs/1601.06233v1) (January 2016), §A.4, Lemma A.5 and eqs. (74)–(75) (pp. 42–43), and the proof in §B.7 (pp. 46–51); the wording and numbering of the published version were not checked.
