# Consistency of the empirical causal tail coefficients

Let $X=(X_1,\ldots,X_p)$ follow a [heavy-tailed linear model](../heavy-tailed-linear-scm-causal-tail-asymmetry.md) on a finite directed acyclic graph, with positive edge weights, independent continuous disturbances with comparable regularly varying upper tails of common index $\alpha>0$, and negligible lower tails. Suppose each marginal distribution function $F_i$ has density $f_i$ satisfying the von Mises condition

$$
\lim_{x\to\infty}\frac{x f_i(x)}{1-F_i(x)}=\alpha.
$$

For $n$ independent copies of the whole vector $X$, let $k_n$ be an integer with $1\le k_n<n$ for $n\ge2$, $k_n\to\infty$, and $k_n/n\to0$. For each distinct $j,i$, form the [rank estimate](../causal-tail-coefficient.md) $\widehat{\Gamma}^{(n,k_n)}_{ji}$ by averaging the empirical marginal rank of $X_i$ over the $k_n$ observations having largest $X_j$. Then $\widehat{\Gamma}^{(n,k_n)}_{ji}$ converges in probability to the population coefficient $\Gamma_{ji}$.

## Depends on

- [Causal tail coefficient and its rank-based estimator](../causal-tail-coefficient.md)
- [Exact causal tail coefficient asymmetry in heavy-tailed linear SCMs](../heavy-tailed-linear-scm-causal-tail-asymmetry.md)

## Proof depends on

- [Causal tail coefficient and its rank-based estimator](../causal-tail-coefficient.md)
- [Exact causal tail coefficient asymmetry in heavy-tailed linear SCMs](../heavy-tailed-linear-scm-causal-tail-asymmetry.md): the model and the existence of the population limit.
- [Relative localization of an intermediate upper order statistic](intermediate-upper-order-statistic-localization.md): bounds the relative error of the random exceedance cutoff in Appendix B.3, (17)–(19).
- [Breiman's lemma and the single-big-jump principle for regularly varying sums](../../../infinite-divisibility-regular-variation/multivariate-regular-variation-extremal-graphs/breiman-lemma-and-single-big-jump.md): the extreme tail of the weighted sum is controlled by the contribution of one large disturbance, as in Appendix B.3, (16) and (20).

## Sources

- N. Gnecco, N. Meinshausen, J. Peters, and S. Engelke, *Causal discovery in heavy-tailed models*, Ann. Statist. 49 (2021), 1755–1778, [doi:10.1214/20-AOS2021](https://doi.org/10.1214/20-AOS2021), §2.3, equations (8)–(9), Theorem 2 and Remark 1; proof in Appendix B.3. Locators checked in [arXiv:1908.05097v3](https://arxiv.org/abs/1908.05097v3).
