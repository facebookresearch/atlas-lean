# Gaussian recursion for the continuation density

Let $0<t_1<\cdots<t_K\le 1$ be deterministic times, and suppose the centered jointly Gaussian vector $(Z_1,\ldots,Z_K)$ has covariance $\operatorname{Cov}(Z_j,Z_k)=\sqrt{t_j/t_k}$ for $j\le k$. For positive finite boundaries $c_1,\ldots,c_{K-1}$, put $C_0=\Omega$ and $C_j=\bigcap_{i=1}^j\{|Z_i|<c_i\}$ for $1\le j<K$. Let $f_k$ be the density of the finite measure $A\mapsto\mathbb P(C_{k-1},Z_k\in A)$ on $\mathbb R$; it is not divided by the probability of continuation.

Write $\varphi_{\sigma^2}$ for the centered normal density of variance $\sigma^2>0$. One version of the densities is $f_1=\varphi_1$ and, for $2\le k\le K$,

$$
f_k(z)=\int_{-c_{k-1}}^{c_{k-1}} f_{k-1}(x)\,\varphi_{1-r_k^2}(z-r_kx)\,dx,
\qquad r_k=\sqrt{t_{k-1}/t_k}.
$$

## Depends on

- [Canonical joint-normal information-time test statistics](../canonical-joint-normal-information-time-statistics.md)

## Proof depends on

- [Canonical joint-normal information-time test statistics](../canonical-joint-normal-information-time-statistics.md), in its Brownian-scale form.

## Sources

- `gsDesign2`, [“Numerical Integration Non-Proportional Effect Size in Group Sequential Design,” § “Recursive algorithms for numerical integration”](https://github.com/keaven/gsDesign2/blob/ad8222494c6995074cdff9a9a9d2e71010676928/vignettes/story_npe_integration.Rmd#L65-L101), equations (2)–(4), for the unnormalized sub-density recursion on an arbitrary continuation interval. Here the effect parameter is zero and the interval is $(-c_{k-1},c_{k-1})$. Endpoint conventions in the source give the same integral because the joint Gaussian has a density.
- StataCorp, [*Stata 18 Adaptive Designs: Group Sequential Trials Reference Manual*](https://www.stata.com/manuals18/adapt.pdf), `gsbounds`, “Methods and formulas,” pp. 68–69, (1)–(2), for the Gaussian law, two-sided boundaries and recursive integration.
