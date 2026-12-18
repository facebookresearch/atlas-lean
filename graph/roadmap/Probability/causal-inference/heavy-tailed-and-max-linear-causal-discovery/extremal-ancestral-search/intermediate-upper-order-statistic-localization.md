# Relative localization of an intermediate upper order statistic

Let $Y_1,\ldots,Y_n$ be independent observations from the same real distribution with cumulative distribution function $F$ and density $f=F'$. Assume an unbounded upper tail with $1-F(x)$ regularly varying at infinity of index $-\alpha$, $\alpha>0$, and assume the von Mises condition

$$
\lim_{x\to\infty}\frac{x f(x)}{1-F(x)}=\alpha.
$$

Write $F^{\leftarrow}(u)=\inf\{y:F(y)\ge u\}$ for the quantile and $U(t)=F^{\leftarrow}(1-1/t)$ for $t>1$. For integers $1\le k_n<n$ with $k_n\to\infty$ and $k_n/n\to0$, let $Y_{(n-k_n)}$ be the $(n-k_n)$th smallest observation. Then, for every $\varepsilon>0$,

$$
\mathbb P\!\left(\left|\frac{Y_{(n-k_n)}}{U(n/k_n)}-1\right|<\varepsilon\right)\longrightarrow 1.
$$

The deterministic quantile is positive for all sufficiently large $n$ because the upper endpoint is infinite.

## Depends on

- [Regularly varying function](../../../infinite-divisibility-regular-variation/regular-variation/is-regularly-varying.md)

## Sources

- N. Gnecco, N. Meinshausen, J. Peters, and S. Engelke, *Causal discovery in heavy-tailed models*, Ann. Statist. 49 (2021), 1755–1778, [doi:10.1214/20-AOS2021](https://doi.org/10.1214/20-AOS2021), Appendix B.3, the quantile in (17), the relative threshold estimate (18), and the event (19) with probability tending to one in [arXiv:1908.05097v3](https://arxiv.org/abs/1908.05097v3). The argument at (18) is for one marginal under the displayed upper-tail condition.
