# Consistency of the sample EASE order

Let $X=(X_1,\ldots,X_p)$ with fixed $p\ge2$ follow a [heavy-tailed linear model](../heavy-tailed-linear-scm-causal-tail-asymmetry.md) on a finite directed acyclic graph $G$ with positive edge weights. The disturbances are independent and continuous with comparable regularly varying upper tails of common index $\alpha>0$ and negligible lower tails. Observe all $p$ components in each of $n$ independent copies of $X$. Assume every marginal distribution function $F_i$ has a density $f_i$ satisfying

$$
\lim_{x\to\infty}\frac{x f_i(x)}{1-F_i(x)}=\alpha.
$$

Let $1\le k_n<n$ for $n\ge2$, with $k_n\to\infty$ and $k_n/n\to0$. Let $\widehat\pi_n$ be the output of [EASE](ease-ordering-rule.md) using the matrix of [rank-based tail estimates](../causal-tail-coefficient.md) for the $k_n$ upper observations in each starting variable, with a fixed rule for ties. If $\Pi_G$ denotes the set of topological orders of $G$, then

$$
\lim_{n\to\infty}\mathbb P(\widehat\pi_n\in\Pi_G)=1.
$$

This recovers a valid causal order, not necessarily a unique order or the individual edges of $G$.

## Depends on

- [The greedy EASE ordering rule](ease-ordering-rule.md)
- [Causal tail coefficient and its rank-based estimator](../causal-tail-coefficient.md)
- [Exact causal tail coefficient asymmetry in heavy-tailed linear SCMs](../heavy-tailed-linear-scm-causal-tail-asymmetry.md)

## Proof depends on

- [Consistency of the empirical causal tail coefficients](ease-tail-coefficient-consistency.md): each error converges to zero in probability.
- [EASE stability under a half-gap perturbation](ease-half-gap-stability.md): the model gives a fixed positive gap. There are only finitely many pairs, so the error bound tends to zero.

## Sources

- N. Gnecco, N. Meinshausen, J. Peters, and S. Engelke, *Causal discovery in heavy-tailed models*, Ann. Statist. 49 (2021), 1755–1778, [doi:10.1214/20-AOS2021](https://doi.org/10.1214/20-AOS2021), §3.2, Corollary 1; locator checked in [arXiv:1908.05097v3](https://arxiv.org/abs/1908.05097v3).
