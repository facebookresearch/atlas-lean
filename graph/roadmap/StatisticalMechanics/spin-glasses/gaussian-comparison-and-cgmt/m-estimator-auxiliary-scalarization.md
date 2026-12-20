# Scalarization of the auxiliary optimization of a regularized M-estimator

The auxiliary optimization of a regularized M-estimator reduces to a convex–concave min-max problem in four scalar variables, two of which are the norms of the primal and dual vectors.

Work in the setting of [regularized M-estimation in the proportional regime](regularized-m-estimation-proportional-regime.md), with the auxiliary optimization value $\phi(g, h)$ and the scalar objective $\mathcal{R}_n$ of [the primary and auxiliary optimizations of the M-estimator](m-estimator-primary-and-auxiliary-optimizations.md), for constants $K_\alpha, K_\beta > 0$.

**Lemma (Scalarization of the AO; Thrampoulidis, Lemma B.1.4).**

1. The auxiliary optimization has the same optimal value as the scalar problem:

    $$
    \phi(g, h) = \frac{1}{n}\Bigl\{\mathcal{L}(z) + \lambda f(x_0)\Bigr\} + \inf_{0 \le \alpha \le K_\alpha,\; \tau_g > 0}\;\; \sup_{0 \le \beta \le K_\beta,\; \tau_h > 0}\;\; \mathcal{R}_n(\alpha, \tau_g, \beta, \tau_h).
    $$

2. $\mathcal{R}_n$ is continuous on its domain, jointly convex in $(\alpha, \tau_g)$ and jointly concave in $(\beta, \tau_h)$.
3. The order of the infimum and the supremum in the scalar problem can be exchanged without changing its value.

## Depends on

- [Regularized M-estimation in the proportional regime](regularized-m-estimation-proportional-regime.md): the model and the Moreau envelope
- [Primary and auxiliary optimizations for a regularized M-estimator](m-estimator-primary-and-auxiliary-optimizations.md): $\phi(g, h)$ and $\mathcal{R}_n$

## Proof depends on

None.

## Proof sketch

The maximum over the direction of $u$ with $\|u\|_2 = \beta$ is $\beta$ times the norm of the linear coefficient of $u$, and the minimum over the direction of $w$ with $\|w\|_2 = \alpha$ is similar. The resulting objective is jointly convex in $(\alpha, v)$ and jointly concave in $(\beta, s)$, and $\alpha$ ranges over a bounded interval, so Sion's minimax theorem moves the minimum over $\alpha$ outside. Writing each remaining norm as $\|t\|_2 = \inf_{\tau > 0}\{\frac{\tau}{2} + \frac{\|t\|_2^2}{2\tau}\}$ makes the problems in $v$ and $s$ separable. The minimum over $v$ is the Moreau envelope of $\mathcal{L}$ at $\alpha g + z$ with parameter $\tau_g/\beta$. For $\alpha > 0$, completing the square and the relation between the Moreau envelopes of $f$ and $f^*$ turn the problem in $s$ into the Moreau envelope of $f$; for $\alpha = 0$ it gives $-\lambda f(x_0)$, since $\max_s\{s^\top x_0 - f^*(s)\} = f(x_0)$.

## Sources

- C. Thrampoulidis, *Recovering Structured Signals in High Dimensions via Non-Smooth Convex Optimization: Precise Performance Analysis*, Ph.D. thesis, California Institute of Technology, 2016 (defended May 17, 2016), [doi:10.7907/Z998850V](https://doi.org/10.7907/Z998850V), <https://thesis.caltech.edu/9836/07/main.pdf>: Appendix B.1, eq. (B.9) (p. 193), Lemma B.1.4 and eq. (B.10) (p. 194), and the proof of Lemma B.1.4 in Appendix B.2 (pp. 198–200). (B.9) (p. 193) prints the α = 0 branch of the subtracted bracket as λf(x₀)/n; the proof (p. 199) computes the minimum over s at α = 0 as −λf(x₀), so that branch is −λf(x₀)/n, and with that value (B.9) is ℛ_n plus (𝓛(z) + λf(x₀))/n, as the text after (B.10) says (p. 194); the statement is written through ℛ_n accordingly.
- C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized $M$-estimators in High-dimensions", [arXiv:1601.06233v1](https://arxiv.org/abs/1601.06233v1) (January 2016), cited in the thesis as [TAH16]: the same lemma as Lemma A.4, with eqs. (72)–(73) (p. 42), and its proof in §B.6 (pp. 45–46). A revised version appeared in *IEEE Transactions on Information Theory* 64 (2018), 5592–5628, [doi:10.1109/TIT.2018.2840720](https://doi.org/10.1109/TIT.2018.2840720); it was not read, and nothing here rests on it.
