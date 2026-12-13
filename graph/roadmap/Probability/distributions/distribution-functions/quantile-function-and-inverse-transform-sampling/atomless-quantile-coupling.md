# Quantile representation on an atomless probability space

Let $(\Omega,\mathcal{F},P)$ be an atomless probability space and let $X\colon\Omega\to\mathbb{R}$ be a random variable with [quantile function](quantile-function/cdf-quantile.md) $q_X\colon(0,1)\to\mathbb{R}$.

**Theorem.** There exists a random variable $U\colon\Omega\to(0,1)$ uniformly distributed on $(0,1)$ under $P$ such that

$$
X = q_X(U) \qquad P\text{-almost surely}.
$$

Consequently, for any other real random variable $Y$ on $(\Omega,\mathcal{F},P)$, the variable $\tilde Y = q_Y(U)$ has the same distribution as $Y$ and achieves equality $E[X\tilde Y] = \int_0^1 q_X(t)\,q_Y(t)\,dt$ in the [Hardy–Littlewood rearrangement inequality](hardy-littlewood-rearrangement-inequality.md).

## Depends on

- [Quantile function of a real measure](quantile-function/cdf-quantile.md)

## Proof depends on

- [Has Law gen Inv cdf](has-law-gen-inv-cdf.md)

## Proof route

Write $F_X$ for the distribution function of $X$. On the atomless space $(\Omega,\mathcal{F},P)$, for each jump point $x$ of $F_X$ with $P(X=x) > 0$, use atomlessness to construct a random variable uniformly distributed on $(F_X(x-), F_X(x)]$ on the event $\{X = x\}$, and set $U = F_X(X)$ on the complement of the union of the countable set of atoms of the law of $X$. Then $U$ is uniformly distributed on $(0,1)$ and $q_X(U) = X$ almost surely; by [Has Law gen Inv cdf](has-law-gen-inv-cdf.md), $\tilde Y = q_Y(U)$ has the law of $Y$.

## Sources

- Hans Föllmer and Alexander Schied, *Stochastic Finance: An Introduction in Discrete Time*, 4th ed., de Gruyter, 2016, [doi:10.1515/9783110463453](https://doi.org/10.1515/9783110463453), Appendix A (quantile functions and construction of a coupling uniform variable on an atomless space).
