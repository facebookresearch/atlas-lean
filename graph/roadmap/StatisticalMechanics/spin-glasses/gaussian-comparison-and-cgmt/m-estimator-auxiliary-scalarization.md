# Scalarization of the auxiliary optimization of a regularized M-estimator

The auxiliary optimization of a regularized M-estimator reduces to a convex–concave min-max problem in four scalar variables, two of which are the norms of the primal and dual vectors.

Work in the setting of [regularized M-estimation in the proportional regime](regularized-m-estimation-proportional-regime.md), with the auxiliary optimization value $\phi(g, h)$ and the scalar objective $\mathcal{R}_n$ of [the primary and auxiliary optimizations of the M-estimator](m-estimator-primary-and-auxiliary-optimizations.md), for constants $K_\alpha, K_\beta > 0$.

**Lemma (Scalarization of the AO; Thrampoulidis–Abbasi–Hassibi, Lemma A.4).**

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

- C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized $M$-Estimators in High Dimensions", *IEEE Transactions on Information Theory* 64 (2018), 5592–5628, [doi:10.1109/TIT.2018.2840720](https://doi.org/10.1109/TIT.2018.2840720). Read in the arXiv version, [arXiv:1601.06233v1](https://arxiv.org/abs/1601.06233v1) (January 2016), §A.3, eq. (72) and Lemma A.4, and §A.4, eq. (73) (p. 42), and the proof in §B.6 (pp. 45–46); the wording and numbering of the published version were not checked. v1's (72) (p. 42) prints the α = 0 branch of the subtracted bracket as λf(x₀)/n; §B.6 (p. 46) computes that term as −λf(x₀)/n, and with that value (72) is ℛ_n plus (𝓛(z) + λf(x₀))/n, as (73) records; the statement is written through ℛ_n accordingly.
